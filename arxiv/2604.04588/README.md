# Noisy Nonreciprocal Pairwise Comparisons (`arXiv:2604.04588v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jean-Pierre Magnot**, *"Noisy Nonreciprocal Pairwise Comparisons: Scale
Variation, Noise Calibration, and Admissible Ranking Regions"* (`arXiv:2604.04588v1`).

## Formalization Notes

Source: Jean-Pierre Magnot, *"Noisy Nonreciprocal Pairwise Comparisons: Scale Variation, Noise
Calibration, and Admissible Ranking Regions"*, `arXiv:2604.04588v1`
(`main_19_.tex`).

### 1. Classical additive consistency on pairwise distinct triples at `n = 2`

- **Location**: Section 1.2, Proposition and proof (`main_19_.tex`,
  lines 182–217, classical additive consistency equation).
- **Source statement**: For a real matrix `A = (a_{ij})_{1 \le i,j \le n}` with `a_{ii} = 0` for
  all `i`, if `a_{ik} = a_{ij} + a_{jk}` for all pairwise distinct `i, j, k`, then there exists
  `u \in \mathbb R^n` such that `a_{ij} = u_i - u_j` for all `i, j`, and in particular `A` is
  reciprocal (`a_{ji} = -a_{ij}`).
- **Note**: The proof in `main_19_.tex` (lines 208–212) applies the consistency relation to the
  triple `(r, j, r)`, in which the first and third indices coincide rather than being pairwise
  distinct. When `n = 2`, there are no pairwise distinct triples `(i, j, k)`, so the hypothesis
   restricted to pairwise distinct indices holds vacuously for every zero-diagonal `2 × 2` real
  matrix, including nonreciprocal matrices such as
  \[
  A = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix},
  \]
  for which `a_{12} + a_{21} = 3 \neq 0` and no score vector `u \in \mathbb R^2` satisfies
  `a_{ij} = u_i - u_j`. For `n \ge 3` (and trivially for `n \le 1`), choosing a third distinct
  index `z \notin \{i, j\}` yields `a_{zj} = a_{zi} + a_{ij}` and `a_{zi} = a_{zj} + a_{ji}`,
  recovering `a_{ji} = -a_{ij}` and `a_{ij} = u_i - u_j` from pairwise distinct triples alone.
- **Lean formalization**:
  - Counterexample at `n = 2`: `Papers.arxiv_2604_04588.card_two_additivelyConsistent_counterexample`
    (`Papers/arxiv-2604.04588/LeastSquares.lean`).
  - Repaired characterization for `Fintype.card ι ≠ 2`:
    `Papers.arxiv_2604_04588.exists_centered_rankMatrix_of_diag_eq_zero`,
    `Papers.arxiv_2604_04588.exists_rankMatrix_of_diag_eq_zero`,
    `Papers.arxiv_2604_04588.isReciprocal_of_diag_eq_zero_of_isAdditivelyConsistent`, and
    `Papers.arxiv_2604_04588.isAdditivelyConsistent_iff_exists_rankMatrix`
    (`Papers/arxiv-2604.04588/LeastSquares.lean`).

### 2. Plug-in correlation `\widehat\rho` and positive semidefiniteness of `\widehat\Sigma_u`

- **Location**: Section 4.5 (`main_19_.tex`, lines 870–875,
  opposite-pair residual correlation equation) and Section 5.3 (`main_19_.tex`, lines 1034–1076,
  calibrated covariance and Gaussian uncertainty law equations).
- **Source construction**: Section 4.5 defines the opposite-pair residual dependence estimator
  \[
  \widehat\rho:= \frac{3}{2}\,\frac{IR_2(\widehat E)}{IC_2(\widehat E)} - 1,
  \]
  and Section 5.3 substitutes `\widehat\sigma` and `\widehat\rho` into the population covariance
  formula `\mathrm{Cov}(\widehat u - u) = \frac{(1 - \rho)\sigma^2}{2n}(I - \frac{1}{n}J)` to
  obtain
  \[
  \widehat\Sigma_u = \frac{(1 - \widehat\rho)\widehat\sigma^2}{2n}\left(I - \frac{1}{n}J\right)
  \]
  as the covariance matrix of the calibrated Gaussian uncertainty law
  `U^\ast \sim \mathcal N_{\mathcal H}(\widehat u, \widehat\Sigma_u)` on the centered score
  hyperplane `\mathcal H`.
- **Note**: While the population covariance matrix `\mathrm{Cov}(\widehat u - u)` is positive
  semidefinite for all `\rho \le 1`, the centered scale-deformation estimator `\widehat s` removes
  row/column deviations of `H = (X + X^\top)/2` around the global off-diagonal symmetric mean
  `\bar r = \frac{1}{n}\sum_i \sum_{j \neq i} H_{ij}`, leaving `\bar r` in the symmetric residual
  `H(\widehat E)`. By the orthogonal residual identity
  \[
  (1 - \widehat\rho)\widehat\sigma^2
  = \frac{2}{3} IC_2(\widehat E) - \frac{1}{2} IR_2(\widehat E)
  = \frac{2}{(n-1)(n-2)}\sum_{i \neq j} K(\widehat E)_{ij}^2
    + \frac{4}{3n(n-1)(n-2)}\sum_{i \neq j}\Bigl(H(\widehat E)_{ij} - \frac{\bar r}{n-1}\Bigr)^2
    - \frac{4\bar r^2}{3(n-1)^2},
  \]
  finite-sample realizations with `\bar r \neq 0` can yield `\widehat\rho > 1` and
  `(1 - \widehat\rho)\widehat\sigma^2 < 0`, so `\widehat\Sigma_u` is not positive semidefinite
  without restricting to `0 \le (1 - \widehat\rho)\widehat\sigma^2` (or `\bar r = 0`). In
  particular, on `n = 4`, the zero-diagonal matrix `X_{ij} = 1 - \delta_{ij}` (and an open
  neighborhood of it carrying positive probability under any non-degenerate Gaussian perturbation
  model) satisfies `\widehat u = 0`, `\widehat s = 0`, `IR_2(\widehat E) = 4`,
  `IC_2(\widehat E) = 1`, `\widehat\sigma^2 = 1/3`, `\widehat\rho = 5 > 1`, and
  `(1 - \widehat\rho)\widehat\sigma^2 = -4/3 < 0`.
- **Lean formalization**:
  - Counterexamples on `Fin 4`: `Papers.arxiv_2604_04588.rhoHat_gt_one_counterexample`
    (`Papers/arxiv-2604.04588/Indicators.lean`) and
    `Papers.arxiv_2604_04588.not_posSemidef_sigmaHatU_counterexample`
    (`Papers/arxiv-2604.04588/RankingRegions.lean`).
  - Exact population covariance and domain characterization:
    `Papers.arxiv_2604_04588.integral_mul_uHat_sub`
    (`Papers/arxiv-2604.04588/FiniteSampleMoments.lean`),
    `Papers.arxiv_2604_04588.twoThirds_IC2_sub_half_IR2_residualMatrix` and
    `Papers.arxiv_2604_04588.rhoHat_le_one_of_symmRowSumMean_eq_zero`
    (`Papers/arxiv-2604.04588/Indicators.lean`), and
    `Papers.arxiv_2604_04588.posSemidef_sigmaHatU_iff`,
    `Papers.arxiv_2604_04588.posSemidef_sigmaHatU_of_symmRowSumMean_eq_zero`,
    `Papers.arxiv_2604_04588.covMatrix_gaussianRankingLaw`, and
    `Papers.arxiv_2604_04588.sum_rankingRegionProb_eq_one_of_pos`
    (`Papers/arxiv-2604.04588/RankingRegions.lean`).

## Source & Attribution

- **Title**: *Noisy Nonreciprocal Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions*
- **Author(s)**: Jean-Pierre Magnot
- **Copyright**: Copyright © 2026 Jean-Pierre Magnot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.04588 (`arXiv:2604.04588v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, propositions, algebraic decompositions, stochastic moment identities, Gaussian
ranking-region probability theorems, and worked analytical examples from compiled Sections 1–7 of
`arXiv:2604.04588v1` (`main_19_.tex`) are formalized inside
`namespace Papers.arxiv_2604_04588` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture or
preprint hypotheses.

Scope and formalization notes:

- **Statement refinements (`## Formalization Notes`)**: Two compiled-source domain conditions are documented in
  `## Formalization Notes` alongside explicit counterexamples and repaired characterizations: (1) classical
  additive consistency on pairwise distinct triples implies reciprocity for `n \neq 2` (failing
  vacuously at `n = 2`), and (2) positive semidefiniteness of the plug-in covariance estimator
  `\widehat\Sigma_u` for `n \ge 2` holds if and only if `0 \le (1 - \widehat\rho)\widehat\sigma^2`
  (which holds automatically whenever the symmetric off-diagonal global mean `\bar r` vanishes,
  whereas `\bar r \neq 0` can yield `\widehat\rho > 1`).
- **Monte Carlo simulation table (Section 7.1 Step 6)**: The `10^5`-replication Monte Carlo table
  in Section 7.1 Step 6 (`main_19_.tex`, lines 1606–1617) reports empirical random-sampling
  frequencies rather than closed-form theorems. In `WorkedExamples.lean`, the exact product-Gaussian
  perturbation law `ex1NoiseLaw σ`, vanishing error probabilities at `σ = 0` (`ex1Probs_zero`), and
  strict positivity `0 < p_{\mathrm{Both}}(\sigma)` (hence `0 < p_{\mathrm{NA}}(\sigma)` and
  `0 < p_{\mathrm{WR}}(\sigma)`) for every `σ > 0` (`ex1BothProb_pos`) are proved analytically, and
  all analytical entries of the Section 7.2 parameter-study table at `\tau \in \{0, 0.5, 1\}` are
  verified with exact identities and rigorous interval bounds (`ex2_table_at_zero`,
  `ex2_table_at_half`, `ex2_table_at_one`).

## Module Map

- `Papers/arxiv-2604.04588.lean`: top-level umbrella module re-exporting all formalization leaves.
- `Papers/arxiv-2604.04588/Defs.lean`: foundational definitions and `@[simp]` evaluation APIs for
  reciprocity, additive consistency, centered hyperplanes, scale-deformed matrices, ranking
  compatibility and `rankingGap`, antisymmetric/symmetric decomposition, least-squares objectives
  and estimators `\widehat u` and `\widehat s`, residuals `\widehat E` and `\widehat E^\sharp`,
  indicators `IR_2` and `IC_2`, estimators `\widehat\sigma` and `\widehat\rho`, diagnostics
  `\Lambda` and `\Gamma`, covariance matrices, `gaussianRankingLaw`, and strict ranking regions.
- `Papers/arxiv-2604.04588/LeastSquares.lean`: classical additive consistency characterization for
  `Fintype.card ι ≠ 2` and `2 × 2` counterexample, ranking compatibility under
  `2 \|s\|_\infty < \mathrm{gap}(u)` and boundary sharpness, unique centered least-squares
  optimality of `\widehat u` and `\widehat s`, Frobenius Pythagoras theorem, and residual
  invariance.
- `Papers/arxiv-2604.04588/Indicators.lean`: orthogonal decompositions of `IR_2` and `IC_2`,
  characterization of `IC_2(Y) = 0`, properties of `\widehat\sigma^2` and `\widehat\rho`, exact
  residual decomposition of `(1 - \widehat\rho)\widehat\sigma^2`, sufficiency of `\bar r = 0`, and
  `Fin 4` counterexample with `\widehat\rho = 5`.
- `Papers/arxiv-2604.04588/ScaleDiagnostics.lean`: Euclidean norm ratio formula for `\Lambda`,
  ranking-compatibility criterion `\Gamma < 1`, equality `\widehat u(X^\sharp) = \widehat u(X)`,
  brutal residual decomposition `\widehat E^\sharp = \widehat E + \widehat S`, and deterministic
  variance and opposite-pair correlation inflation under brutal projection.
- `Papers/arxiv-2604.04588/NoiseCalibration.lean`: homogeneous random perturbation model
  `WorkingNoiseSpace`, joint product-Gaussian inhabitation witness for all `\sigma \in \mathbb R`
  and `-1 \le \rho \le 1`, and exact raw and scale-shifted expectations of `IR_2` and `IC_2`.
- `Papers/arxiv-2604.04588/FiniteSampleMoments.lean`: exact finite-`n` expectations of
  `IR_2(\widehat E)`, `IC_2(\widehat E)`, `(1 - \widehat\rho)\widehat\sigma^2`,
  `IR_2(\widehat E^\sharp)`, and `IC_2(\widehat E^\sharp)`, plus unbiasedness and population
  covariance `\mathrm{Cov}(\widehat u - u) = \frac{(1 - \rho)\sigma^2}{2n}(I - \frac{1}{n}J)`.
- `Papers/arxiv-2604.04588/RankingRegions.lean`: Borel measurability and partition properties of
  the `n!` strict ranking regions, bridge to `ProbabilityTheory.zeroSumCovMatrix` and
  `ProbabilityTheory.zeroSumGaussian`, positive-semidefiniteness characterization of
  `\widehat\Sigma_u`, support/mean/covariance/pairwise marginals of `gaussianRankingLaw`,
  sum-to-one over `n!` ranking regions, central-region diffusivity monotonicity under covariance
  inflation, equispaced scores, Shannon entropy, and total variation distance.
- `Papers/arxiv-2604.04588/WorkedExamples.lean`: strict ranking admissibility and three-cycle
  obstruction, worked `4 × 4` example of non-admissibility and least-squares rank reversal, local
  Gaussian perturbation positivity for all `\sigma > 0`, and one-parameter scale-deformation study
  `\tau \in [0, 9/8)` with exact brutal indicator expectations, apparent calibration curves, and
  numerical table enclosures.
