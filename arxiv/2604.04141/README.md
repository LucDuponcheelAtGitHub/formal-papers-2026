# On Data Thinning for Model Validation in Small Area Estimation

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Data Thinning for Model Validation in Small Area Estimation*
- **Author(s)**: Sho Kawano, Paul A. Parker, Zehang Richard Li
- **Copyright**: Copyright © 2026 Sho Kawano, Paul A. Parker, Zehang Richard Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04141 (`arXiv:2604.04141v3`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Pinned source**: `arXiv:2604.04141v3` (`main.tex`).
- **Repaired source discrepancies**: Two minor discrepancies in `arXiv:2604.04141v3` (the strong-shrinkage boundary regime `∑_i (d_i + σ²)² (σ² - d_i) / d_i ≤ 0`, e.g., `σ² ≤ d_i` across areas, in Proposition 3.8 and the `ε`/`1 - ε` parameter swap in Appendix I) are documented in [Formalization Notes](#formalization-notes), accompanied by concrete counterexample theorems and sharp repaired theorems proved under standard Lean axioms.
- **Empirical / numerical sections**: The simulation studies, PUMS Los Angeles illustrative plots, and Monte Carlo figures/tables in Sections 2.3, 6.2–6.3, and Appendix B/I-plot are numerical experiments rather than mathematical theorems; the spatial Moran operator underlying Section 6.1 is formalized in `FayHerriotModel.lean`.

## Module Map

- **`Papers/arxiv_2604_04141.lean`**: Top-level umbrella re-exporting all paper modules.
- **`Papers/arxiv_2604_04141/MseValidation.lean`**: Gaussian data thinning under known and misspecified variances (Section 2.2, Algorithm 1), finite-population framework (Assumption 3.1, Section 3.1), unbiased MSE estimation (Theorem 3.2, Section 3.2), squared-error bias–variance decomposition (Equation (1)), squared-Gaussian moments (Lemma 8.2, Appendix F), and law-of-total-variance and closed-form MSE-estimator variance (Proposition 3.7, Equations (2)–(3), Section 3.4 & Appendix F).
- **`Papers/arxiv_2604_04141/FayHerriotModel.lean`**: Loewner-order and projection inequalities, Fay–Herriot shrinkage factors `γ_i` and `γ_i(ε)`, WLS and BLUP estimators, Prasad–Rao MSE terms `g_{1i}(ε)` and `g_{2i}(ε)`, intercept-only `g_{2i}`, nested-model dimension monotonicity (Proposition 8.1, Appendix E), and the Moran spatial autocorrelation operator (Section 6.1).
- **`Papers/arxiv_2604_04141/FayHerriotThinning.lean`**: Joint hierarchical Fay–Herriot and Gaussian data-thinning probability space `fhThinningMeasure`, connecting hierarchical expectations `fhFullMSE` and `fhThinnedMSE` to the finite-population oracle MSEs `fullOracleMSE` and `thinnedOracleMSE`.
- **`Papers/arxiv_2604_04141/ThinningGap.lean`**: Fay–Herriot thinning gap under known parameters (Proposition 3.3 and Remark 3.4, Section 3.3), Prasad–Rao `g_{1i} + g_{2i}` MSE and thinning gap under estimated `β` (Proposition 3.5, Section 3.3 & Appendix C), strict monotonicity of the thinning gap in `ε` (Corollary 3.6, Section 3.3 & Appendix D), and joint two-area non-vacuity verification.
- **`Papers/arxiv_2604_04141/VarianceOptimization.lean`**: Exact variance and unique minimizer `ε = 1/2` for the direct estimator (Lemma 8.3, Appendix G), exact variance of the known-parameter Fay–Herriot MSE estimator under `fhThinningMeasure`, strict monotonicity on `[1/2, 1)`, area-specific minimizers `ε_i^* = max {0, 1/2 - d_i / (2 σ²)}`, unique global minimizer on `[0, 1/2)`, sharp interior `(0, 1/2)` existence characterization, concrete counterexample when `σ² ≤ d_i` (Proposition 3.8, Section 3.4 & Appendix H), and two-area joint non-vacuity verification.
- **`Papers/arxiv_2604_04141/RepeatedThinning.lean`**: Repeated single-fold Gaussian data thinning (`R` conditionally independent splits given `y`), unbiasedness for `thinnedOracleMSE`, and exact decomposition of variance into irreducible sampling variance plus `1 / R` times the single-split conditional thinning variance (Section 4).
- **`Papers/arxiv_2604_04141/MultifoldThinning.lean`**: Multi-fold Gaussian data thinning (Section 4 & Appendix I), fold marginal/joint laws and Appendix I parameter-reversal counterexample, unbiasedness of the `K`-fold average MSE estimator, conditional exchangeability and positive pairwise covariance between squared fold residuals, and equivalence of Empirical Simulation Study (ESIM), Gaussian Data Fission (`τ = 1`), and half-split Gaussian data thinning (`ε = 1/2`, Appendix A).
- **`Papers/arxiv_2604_04141/MultifoldComparison.lean`**: Equal-budget (`R = K`, `ε = (K - 1) / K`) bridge between `RepeatedThinning` and `MultifoldThinning`, proving exact conditional and unconditional variance identities and `≤`/`<` variance comparisons under non-negative/positive pairwise fold covariance (Section 4).
- **`Papers/arxiv_2604_04141/LikelihoodValidation.lean`**: Full-data and thinned-data ELPD, classical Gaussian information criteria, plug-in predictive test density and thinned predictive log-likelihood, and conditional and unconditional equivalence between thinned predictive log-likelihood and precision-weighted MSE validation (Section 5 & Appendix J).

### Reusable Library Support

- **`PaperLib.Statistics.Resampling.DataThinning.Basic`**: Paper-independent Gaussian data-thinning probability spaces (`thinningBaseMeasure`, `multiAreaThinningMeasure`), conditional expectation/variance under independence, and squared-Gaussian moments.
- **`PaperLib.Statistics.Resampling.DataThinning.Multifold`**: Paper-independent `K`-fold Gaussian data thinning (`multifoldThinningMeasure`, degenerate conditional distribution on the simplex-sum hyperplane, residual and squared-residual covariances) and Gaussian Data Fission (`dataFissionMeasure`, exact map to `ε = 1/2` thinning).

## Statement Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_04141.*`) |
|---|---|
| Section 2.2, Algorithm 1 | `misspecifiedThinningCov`, `hasLaw_multiAreaFull`, `iIndepFun_multiAreaTrain_div`, `iIndepFun_multiAreaTest_div` |
| Section 3.1–3.2, Assumption 3.1, Theorem 3.2, Equation (1) | `fullOracleMSE`, `thinnedOracleMSE`, `thinnedMSEEstimator`, `integral_thinnedMSEEstimator_eq_thinnedOracleMSE`, `mseEstimator_sq_error_decomp` |
| Section 3.3, Proposition 3.3 | `fhThinnedMSE_fhKnownTrainEstimator`, `fhFullMSE_fhKnownPosteriorMean`, `fhKnownThinnedMSE_sub_fhFullMSE`, `fhKnownThinnedMSE_sub_fhFullMSE_pos` |
| Section 3.3, Remark 3.4 | `fhKnownAreaGap_lt_shrinkage_sq_bound` |
| Section 3.3 & Appendix C, Proposition 3.5 | `fhThinnedMSE_fhBlupTrainEstimator`, `fhFullMSE_fhBlupEstimate`, `fhBlupThinnedMSE_sub_fhFullMSE`, `fhBlupThinnedMSE_sub_fhFullMSE_intercept` |
| Section 3.3 & Appendix D, Corollary 3.6 | `fhKnownThinnedMSE_sub_fhFullMSE_strictAntiOn`, `fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn`, `fhBlupThinnedMSE_sub_fhFullMSE_strictAntiOn_Ioo` |
| Appendix E, Proposition 8.1 | `fhPrasadRaoG2_mono_of_range_le` |
| Appendix F, Lemma 8.2 | `sq_gaussianReal_mean`, `sq_gaussianReal_variance` |
| Section 3.4 & Appendix F, Proposition 3.7, Equations (2)–(3) | `variance_thinnedMSEEstimator_lotv`, `variance_thinnedMSEEstimator_closedForm` |
| Appendix G, Lemma 8.3 | `variance_directTrainEstimator`, `directMSEVariance_min_at_half`, `directMSEVariance_strictMin_at_half`, `directMSEVariance_strictMonoOn_half` |
| Section 3.4 & Appendix H, Proposition 3.8 | `variance_fhMSEEstimator`, `variance_fhMSEEstimator_strictMonoOn_half`, `fhAreaVarFactor_sq_min`, `existsUnique_fhMSEVarianceFormula_min_Ico`, `variance_fhMSEEstimator_interior_min_iff`, `existsUnique_variance_fhMSEEstimator_interior_min_of_lt`, `prop_fh_var_minimize_counterexample` |
| Section 4, Repeated Thinning | `integral_repeatedAvgMSEEstimator_eq_thinnedOracleMSE`, `variance_repeatedAvgMSEEstimator_eq_irreducible_add_inv_mul_reducible` |
| Section 4 & Appendix I, Multi-fold Thinning & Equal-Budget Comparison | `hasLaw_multiAreaMultifoldPair`, `integral_multifoldAvgMSEEstimator_eq_thinnedOracleMSE`, `condVar_multifoldAvgMSEEstimator_eq`, `condVar_multifoldAvgMSEEstimator_eq_repeatedCondAvgMSE_add`, `condVar_repeatedCondAvgMSE_le_multifoldAvgMSEEstimator`, `condVar_repeatedCondAvgMSE_lt_multifoldAvgMSEEstimator`, `variance_multifoldAvgMSEEstimator_eq_repeated_add`, `variance_repeatedAvgMSEEstimator_le_multifoldAvgMSEEstimator`, `variance_repeatedAvgMSEEstimator_lt_multifoldAvgMSEEstimator`, `covariance_sq_multiAreaMultifoldResidual_pos`, `erratum_appI_multifoldTrain_law_ne` |
| Appendix A, ESIM & Dependent Data Fission | `integral_esimTrain_sub_esimTarget_sq`, `integral_esimTrain_sub_true_sq`, `hasLaw_esimPair_eq_dataFission`, `condDistrib_dependentDF`, `map_dependentDF_eq_thinning_half`, `map_esim_fissionToThinning_eq_thinning_half` |
| Section 5 & Appendix J, Likelihood–MSE Equivalence | `thinnedDataELPD_plugIn`, `condExp_thinnedPredictiveLogLik`, `integral_thinnedPredictiveLogLik`, `integral_thinnedPredictiveLogLik_le_iff_thinnedOracleMSE`, `integral_thinnedPredictiveLogLik_lt_iff_thinnedOracleMSE` |
| Section 6.1, Moran Operator | `moranOperator`, `moranOperator_transpose`, `moranOperator_eigenvector_orthogonal` |

## Formalization Notes

The following minor mathematical discrepancies were identified while formalizing Sho Kawano, Paul A. Parker, and Zehang Richard Li, *On Data Thinning for Model Validation in Small Area Estimation* (`arXiv:2604.04141v3`, `main.tex`). Each item is accompanied by a verified counterexample and a sharp repaired theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Boundary case in Proposition 3.8 (Section 3.4 and Appendix H, `main.tex`)

- **Source statement**: Proposition 3.8 (Section 3.4 of `main.tex`) states unconditionally that, under the Fay–Herriot model with known $\beta$ and $\sigma^2$, the MSE-estimator variance $V(\epsilon)$ is minimized at some $\epsilon^* \in (0, 1/2)$ and is strictly increasing on $[1/2, 1)$.
- **Discrepancy**: The strict monotonicity on $[1/2, 1)$ and the area-specific formula $\epsilon_i^* = \max\{0, 1/2 - d_i / (2\sigma^2)\}$ hold unconditionally for all $m \ge 1$, $\sigma^2 > 0$, and $d_i > 0$. However, the open-interval existence claim $\epsilon^* \in (0, 1/2)$ fails whenever $V'(0) \ge 0$, which is equivalent to
  $$\sum_{i=1}^m \frac{(d_i + \sigma^2)^2 (\sigma^2 - d_i)}{d_i} \le 0.$$
  In that strong-shrinkage regime (for example, whenever $\sigma^2 \le d_i$ for all areas), $V'(\epsilon) > 0$ for all $\epsilon \in (0, 1)$, so $V$ is strictly increasing on $[0, 1)$, its unique minimizer on $[0, 1)$ is the boundary value $\epsilon^* = 0$, and no minimizer exists in $(0, 1/2)$ or $(0, 1)$. (In the proof in Appendix H of `main.tex`, boundedness of $V(\epsilon)$ as $\epsilon \to 0^+$ rules out $\epsilon^* \ge 1/2$ but does not ensure $V'(0) < 0$.)
- **Counterexample**: `Papers.arxiv_2604_04141.prop_fh_var_minimize_counterexample` (`Papers/arxiv_2604_04141/VarianceOptimization.lean`) exhibits a concrete full-rank Fay–Herriot model ($m = 1$, $p = 1$, $X = [1]$, $\beta = [0]$, $\sigma^2 = 1$, $d = [2]$) satisfying all standing model hypotheses, for which the genuine `fhThinningMeasure` MSE-estimator variance is strictly increasing on $(0, 1)$ and has no minimizer in $(0, 1/2)$ or $(0, 1)$.
- **Sharp repair**:
  - `Papers.arxiv_2604_04141.existsUnique_fhMSEVarianceFormula_min_Ico`: Unconditionally for $m \ge 1$, $\sigma^2 > 0$, $d_i > 0$, $V$ has a unique global minimizer on $[0, 1)$, lying in $[0, 1/2)$.
  - `Papers.arxiv_2604_04141.variance_fhMSEEstimator_interior_min_iff` (and `fhMSEVarianceFormula_interior_min_iff`): An interior minimizer $\epsilon^* \in (0, 1/2)$ exists for the genuine `fhThinningMeasure` variance if and only if $\sum_{i=1}^m (d_i + \sigma^2)^2 (\sigma^2 - d_i) / d_i > 0$.
  - `Papers.arxiv_2604_04141.existsUnique_variance_fhMSEEstimator_interior_min_of_lt`: In particular, if $d_i < \sigma^2$ for all $i$, a unique interior minimizer $\epsilon^* \in (0, 1/2)$ exists.

### 2. Reversed training-fraction parameter in Appendix I (`main.tex`)

- **Source statement**: In Appendix I (`main.tex`), for $K \ge 2$ equal folds $y_i^{(k)} \sim N(\theta_i / K, d_i / K)$ and $\epsilon = (K - 1) / K$, the training sum $y_i^{(-k)} := y_i - y_i^{(k)}$ is stated to have marginal distribution $N((1 - \epsilon)\theta_i, (1 - \epsilon)d_i)$.
- **Discrepancy**: With $\epsilon = (K - 1) / K$, we have $1 - \epsilon = 1 / K$, whereas $y_i^{(-k)}$ is the sum of $K - 1$ independent folds and therefore has marginal distribution $N(\epsilon \theta_i, \epsilon d_i) = N(\frac{K-1}{K}\theta_i, \frac{K-1}{K}d_i)$; the factors $\epsilon$ and $1 - \epsilon$ are swapped in the stated marginal distribution.
- **Counterexample**: `Papers.arxiv_2604_04141.erratum_appI_multifoldTrain_law_ne` (`Papers/arxiv_2604_04141/MultifoldThinning.lean`) verifies for $K = 3$, $\theta = 1$, $d = 1$ ($\epsilon = 2/3$) that the law of `multifoldTrain 0` under `multifoldThinningMeasure 3 1 1` is $N(\epsilon, \epsilon) = N(2/3, 2/3) \ne N(1 - \epsilon, 1 - \epsilon) = N(1/3, 1/3)$.
- **Repair**: `Papers.arxiv_2604_04141.hasLaw_multiAreaMultifoldTrain_coord` and `hasLaw_multiAreaMultifoldPair` prove the exact marginal law $N(\epsilon \theta_i, \epsilon d_i)$ and exact joint-law equivalence with single-split Gaussian data thinning at $\epsilon = (K - 1)/K$, under which all multi-fold unbiasedness and variance-comparison results in Section 4 hold.
