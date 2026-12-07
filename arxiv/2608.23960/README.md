# Learning from Uncertainty-dependent Missing Labels for Semi-supervised Classification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Learning from Uncertainty-dependent Missing Labels for Semi-supervised Classification* (`arXiv:2608.23960v1`), by You-Gan Wang, Jinran Wu, and Geoffrey J. McLachlan, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: You-Gan Wang, Jinran Wu, and Geoffrey J. McLachlan, *"Learning from Uncertainty-dependent Missing Labels for Semi-supervised Classification"*, `arXiv:2608.23960v1` (`AoS_2026-07_.tex`, publication date `2026-08-25`).

### 1. Section 3.3, Lemma 3.3 (`AoS_2026-07_.tex:769–802`)

#### Note

Lemma 3.3 assumes that two regular densities $f_0, f_1$ on $\mathbb{R}$ with equal priors $1/2$ satisfy $f_1(y_0) = f_0(y_0)$ at some point $y_0$, that $\Lambda(y) = \log\{f_1(y)/f_0(y)\}$ is differentiable in a neighborhood of $y_0$ with $\Lambda'(y_0) \ne 0$, and that the marginal density $f_Y(y) = \{f_0(y) + f_1(y)\}/2$ is continuous at $y_0$ with $f_Y(y_0) > 0$, and concludes that the Tsybakov margin condition holds with exponent $\alpha = 1$:
$$\Pr\!\left\{\left|\eta_0(Y) - \frac{1}{2}\right| \le t\right\} \le C t \qquad (0 < t \le t_0),$$
where $\eta_0(y) = f_1(y)/\{f_0(y) + f_1(y)\}$.

Because all assumptions are purely local around $y_0$, they do not control $\eta_0(y)$ away from $y_0$: $\eta_0(y)$ can either return to $1/2$ at secondary crossings or decay toward $1/2$ in the tails $|y| \to \infty$ faster than the marginal probability mass $f_Y$.

#### Counterexample in Lean

In `Papers/arxiv_2608_23960/InfoBoundsAndRisk.lean`, let $\varphi$ denote the standard normal density (`gaussianPDFReal 0 1`), and define
$$f_0(y) = \varphi(y)\left(1 - \frac{1}{2} y e^{-2y^2}\right), \qquad f_1(y) = \varphi(y)\left(1 + \frac{1}{2} y e^{-2y^2}\right)$$
(`counterexF0` and `counterexF1`).

- Both functions are smooth and strictly positive everywhere (`counterexF0_pos`, `counterexF1_pos`) and integrate to $1$ (`integral_counterexF0`, `integral_counterexF1`).
- They cross uniquely at $y_0 = 0$ (`counterexF1_eq_counterexF0_iff`), with equal-prior marginal equal to $\varphi$ everywhere (`continuous_equalPriorMarginal_counterex`) and globally differentiable log-likelihood ratio satisfying $\Lambda'(0) = 1 \ne 0$ (`differentiable_logLikelihoodRatio_counterex`).
- For $|y| \ge K$ and $t = e^{-K^2}$, $|\eta_0(y) - 1/2| = \frac{1}{4}|y|e^{-2y^2} \le e^{-y^2} \le t$, whereas $\Pr(Y \in [K, K+1])$ decays only like $e^{-(K+1)^2/2}$. Theorem `counterex_not_tsybakovMargin_one` proves that no constants $C > 0$ and $t_0 > 0$ can satisfy the $\alpha = 1$ margin inequality.

#### Amended statement

Requiring uniform off-neighborhood margin separation away from $y_0$,
$$\forall \delta > 0,\ \exists \varepsilon_0 > 0,\ \forall y,\ \delta \le |y - y_0| \implies \varepsilon_0 \le \left|\eta_0(y) - \frac{1}{2}\right|,$$
confines $\{y : |\eta_0(y) - 1/2| \le t\}$ for small $t$ to the local neighborhood around $y_0$ where $\Lambda'(y_0) \ne 0$ and $f_Y$ is locally bounded. Under this hypothesis, `tsybakovMargin_one_of_twoComponent` establishes the $\alpha = 1$ Tsybakov margin bound, and `excessRisk_isBigOInProb_twoComponent` yields the $O_{\mathbb P}(n^{-1})$ excess-risk rate in Proposition 3.4.

### 2. Section 4.1, Numerical Illustration (`AoS_2026-07_.tex:1090–1115`)

#### Note

For the symmetric homoscedastic two-class Gaussian mixture with $\pi_1 = \pi_2 = 1/2$, $\mu_1 = -\mu_2 = \mu = 0.6$, $\sigma^2 = 1$ (so $\delta = \mu_1 - \mu_2 = 2\mu = 1.2$), missingness proportion $\gamma = 0.5$, and $\alpha_1 = 3$, the source text reports:
$$\mathcal{I}_{CC}^{(\delta)} = 0.25, \qquad \mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)} = 0.41, \qquad \mathcal{I}_{\mathrm{mech}}^{(\delta)} = 0.09,$$
from which it computes $\mathcal{I}_{\mathrm{MCAR}}^{(\delta)} = 0.25 - 0.5 \times 0.41 = 0.04$ and $\mathcal{I}_{\mathrm{MCAR}}^{(\delta)} + \mathcal{I}_{\mathrm{mech}}^{(\delta)} = 0.13$.

Two arithmetic/structural inconsistencies occur in these figures:

1. **Incompatible missing-information value (`0.41`) and MCAR baseline (`0.04`)**: While $\mathcal{I}_{CC}^{(\delta)} = 1/(4\sigma^2) = 0.25$ is exact (`symGaussICC_eq`, `symGaussICC_sectionFourExample`), the law of total covariance $\mathcal{I}_{CC}^{(\delta)} = \mathcal{I}_{UC}^{(\delta)} + \mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)}$ (`symGaussICC_eq_add_symGaussICCMiss`) with $\mathcal{I}_{UC}^{(\delta)} \ge 0$ (`symGaussIUC_nonneg`) forces
   $$\mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)} \le \mathcal{I}_{CC}^{(\delta)} = \frac{1}{4} = 0.25 < 0.41$$
   (`symGaussICCMiss_sectionFourExample_le_quarter`, `symGaussICCMiss_sectionFourExample_lt_reported`). Moreover, even the pointwise variance bound $\tau_1(1-\tau_1) \le 1/4$ gives
   $$\mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)} \le \frac{\mathbb{E}[Y^2]}{4\sigma^4} = \frac{1 + 0.6^2}{4} = 0.34 < 0.41$$
   (`symGaussICCMiss_sectionFourExample_le_var_bound`). Consequently, at $\gamma = 0.5$, the non-informative baseline satisfies
   $$\mathcal{I}_{\mathrm{MCAR}}^{(\delta)} = 0.25 - 0.5\,\mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)} \ge 0.125$$
   (`symGaussIMCAR_sectionFourExample_ge_eighth`), rather than $0.04$.
2. **Comparison of $\mathcal{I}_{\mathrm{MCAR}}^{(\delta)} + \mathcal{I}_{\mathrm{mech}}^{(\delta)}$ with $\mathcal{I}_{\mathrm{obs}}^{(\delta)}$**: By Theorem 3.1 and Remark 1 in Section 4.1 (`AoS_2026-07_.tex:954–1087`),
   $$\mathcal{I}_{\mathrm{obs}}^{(\delta)} = \mathcal{I}_{CC}^{(\delta)} - \mathcal{I}_{CC}^{(\mathrm{miss},r),(\delta)} + \mathcal{I}_{\mathrm{mech}}^{(\delta)} = \mathcal{I}_{\mathrm{MCAR}}^{(\delta)} + \mathcal{I}_{\mathrm{mech}}^{(\delta)} - \left(\mathcal{I}_{CC}^{(\mathrm{miss},r),(\delta)} - \gamma \mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)}\right)$$
   (`symGaussIObs_def`, `symGaussIMCAR_lt_symGaussIObs_iff`), so $\mathcal{I}_{\mathrm{MCAR}}^{(\delta)} + \mathcal{I}_{\mathrm{mech}}^{(\delta)}$ omits the weighting difference $\mathcal{I}_{CC}^{(\mathrm{miss},r),(\delta)} - \gamma \mathcal{I}_{CC}^{(\mathrm{miss}),(\delta)}$ when missingness depends on posterior entropy.

## Source & Attribution

- **Title**: *Learning from Uncertainty-dependent Missing Labels for Semi-supervised Classification*
- **Author(s)**: You-Gan Wang, Jinran Wu, Geoffrey J. McLachlan
- **Copyright**: Copyright © 2026 You-Gan Wang, Jinran Wu, Geoffrey J. McLachlan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.23960 (`arXiv:2608.23960v1`); arXiv math.ST (2026), staged file `AoS_2026-07_.tex` (publication date `2026-08-25`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2608_23960` and compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Formalized coverage of `AoS_2026-07_.tex`:

- **Section 2**: Missingness indicator, joint/marginal densities, posterior class probabilities, posterior uncertainty summaries (Shannon entropy via `Real.binEntropy` in the binary case, regularized negative log-entropy, binary posterior variance, Gini uncertainty), logistic and general inverse-link mechanisms, mechanism weights and residuals, observed-data likelihood (Equation (1)) and log-likelihood, multivariate and univariate score derivatives, and a concrete two-component Gaussian benchmark.
- **Section 3.1**: Complete-data and feature-only score second-moment matrices, law of total covariance, conditional missingness variance and mechanism-curvature matrices (Equations (2)–(7)), MAR (`M ⟂ᵢ[Y; P] Z`) factorization and orthogonality, and Theorem 3.1 (`ahfockMcLachlan_decomp`, `ahfockMcLachlan_decomp_equiv`, `ahfockMcLachlan_decomp_ge_partial`, logistic-link and constant-missingness specializations, mean-zero score covariance).
- **Section 3.2**: Working estimating functions ($\psi_\theta$, $\psi_\xi$, $\psi$), Godambe--Eicker--Huber--White sensitivity ($A$) and variability ($B$) block decompositions, working conditional score covariance (`workingCondMeanScore`, `workingCondVarMatrix`), and working-model Louis second-derivative identity (`hasFDerivAt_marginalScore_eq`, `hasDerivAt_marginalScore_eq`, `fderiv_marginalScore_eq_add_workingCondVarMatrix`) in `Misspecification.lean`; (`GodambeBlocks.lean`) sensitivity-block decompositions (`sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted`, `sensitivityBlockThetaPC_eq_sensitivityMatrix_sub_misspecIMissWeighted`, `sensitivityBlockThetaMech_sigmoid_eq`, `sensitivityBlockThetaMech_sigmoid_of_mech_specified`), covariance orthogonality of $B_{\theta\theta}$ under MAR and correctly specified missingness for general inverse links (`variabilityBlockTheta_cross_eq`, `variabilityBlockTheta_of_mech_specified`), and its logistic-link specialization (`variabilityBlockTheta_sigmoid` in `Misspecification.lean`); and (`SandwichAsymptotics.lean`) Schur-complement variance-inflation inequality (`inv_le_inv_schurComplementInfo`), Godambe and Bartlett sandwich asymptotic normality (`est_tendstoInDistribution_sandwich`, `est_tendstoInDistribution_bartlett`, `est_tendstoInDistribution_godambe`, `_theta`), and a concrete non-degenerate `2 × 2` witness (`exists_misspec_schur_sandwich_witness`).
- **Section 3.3**: Augmented-experiment information inequality (Theorem 3.2), inverse variance bound, Hájek–Le Cam regular-estimator asymptotic covariance lower bound (`regular_estimator_covMatrix_ge_augInfo_inv`), and a.s. measurability characterization of equality; two-component margin lemma (Lemma 3.3, with counterexample to the unguarded statement and amended theorem adding uniform off-neighborhood separation); margin-based excess-risk bounds and stochastic $O_{\mathbb P}(n^{-(1+\alpha)/2})$ / $O_{\mathbb P}(n^{-1})$ rates (Proposition 3.4); and a concrete two-component Gaussian witness (`exists_twoComponent_excessRisk_witness`).
- **Section 4.1 & Section 4.3**: Two-class homoscedastic Gaussian discriminant and posterior ($\tau_1$), symmetric score and entropy-sensitivity closed form, Gaussian mixture measure `symGaussMixLaw` via `TauCeti.Probability.gaussianMixtureMeasure`, exact complete-data information $\mathcal{I}_{CC}^{(\delta)} = 1 / (4 \sigma^2)$, law of total covariance, intercept calibration `exists_symGaussExpectedMissingRate_eq`, favorable-missingness criterion, Markov-kernel joint measure `symGaussJointLaw` on `ℝ × Fin 2 × Bool` instantiating `ahfockMcLachlan_decomp_sigmoid` (`GaussianMixtureBridge.lean`), upper-bound checks at $\mu = 0.6, \sigma^2 = 1$, and the Section 4.3 budget identities and monotonicity in $\gamma$.

**Omitted empirical sections (not formalized):**

- Numerical Monte Carlo simulations, curves, and tables: Section 4.1 parameter-grid simulations and Figure 1, Section 4.2 ($n = 500$) simulation and Table 1, and Section 4.3 Figure 2 optimal-missingness curves.
- Section 5: Empirical case study on the 76-video gastrointestinal endoscopy dataset (Figure 3 and Table 2).

Two statement/numerical discrepancies in the compiled preprint (Lemma 3.3 and the illustrative numerical example in Section 4.1) are documented with Lean counterexamples and amended results in `## Formalization Notes`.

## Module Structure & Source Mapping

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [Setup.lean](Papers/arxiv_2608_23960/Setup.lean) | Section 2, Equation (1) | `mInd`, `marginalDensity`, `posteriorProb`, `posteriorEntropy`, `posteriorEntropy_finTwo_eq_binEntropy`, `regNegLogEntropy`, `binaryPosteriorVar`, `giniUncertainty`, `missingProb`, `mechWeight`, `mechResidual`, `obsUnitLik`, `obsSampleLik`, `obsUnitLogLik`, `hasFDerivAt_obsUnitLogLik`, `gaussianTwoClassDensity` |
| [InformationDecomp.lean](Papers/arxiv_2608_23960/InformationDecomp.lean) | Section 3.1, Equations (2)–(7), Theorem 3.1 | `scoreOuterMatrix`, `covMatrix`, `condMeanScore`, `condVarMatrix`, `weightedCondVarMatrix`, `mechCurvatureMatrix`, `obsScore`, `obsScore_eq_fderiv_obsUnitLogLik`, `ahfockMcLachlan_decomp`, `ahfockMcLachlan_decomp_equiv`, `ahfockMcLachlan_decomp_sigmoid`, `ahfockMcLachlan_decomp_const` |
| [Misspecification.lean](Papers/arxiv_2608_23960/Misspecification.lean) | Section 3.2 | `estScoreTheta`, `estScoreXi`, `estScoreJoint`, `sensitivityMatrix`, `sensitivityBlockTheta_eq_add`, `variabilityMatrix`, `workingCondMeanScore`, `workingCondVarMatrix`, `misspecIMissWeighted`, `hasFDerivAt_posteriorProb`, `hasFDerivAt_marginalScore_eq`, `fderiv_marginalScore_eq_add_workingCondVarMatrix` |
| [GodambeBlocks.lean](Papers/arxiv_2608_23960/GodambeBlocks.lean) | Section 3.2 | `variabilityBlockTheta_cross_eq`, `variabilityBlockTheta_of_mech_specified`, `sensitivityBlockThetaPC_eq_sub_misspecIMissWeighted`, `sensitivityBlockThetaPC_eq_sensitivityMatrix_sub_misspecIMissWeighted`, `sensitivityBlockThetaMech_sigmoid_eq`, `sensitivityBlockThetaMech_sigmoid_of_mech_specified` |
| [SandwichAsymptotics.lean](Papers/arxiv_2608_23960/SandwichAsymptotics.lean) | Section 3.2 | `schurComplementInfo`, `inv_le_inv_schurComplementInfo`, `sandwichCov`, `sandwichCovTheta`, `sandwichCov_eq_inv_of_bartlett`, `estSampleMean`, `est_tendstoInDistribution_sandwich`, `est_tendstoInDistribution_bartlett`, `est_tendstoInDistribution_godambe`, `exists_misspec_schur_sandwich_witness` |
| [InfoBoundsAndRisk.lean](Papers/arxiv_2608_23960/InfoBoundsAndRisk.lean) | Section 3.3, Theorem 3.2, Lemma 3.3, Proposition 3.4 | `desInfoMatrix`, `desInfoMatrix_le_covMatrix`, `covMatrix_inv_le_desInfoMatrix_inv`, `regular_estimator_covMatrix_ge_augInfo_inv`, `desInfoMatrix_eq_covMatrix_iff`, `counterex_not_tsybakovMargin_one`, `tsybakovMargin_one_of_twoComponent`, `excessRisk_eq_two_mul_setIntegral`, `excessRisk_le_of_tsybakovMargin`, `excessRisk_isBigOInProb`, `excessRisk_isBigOInProb_twoComponent`, `exists_twoComponent_excessRisk_witness` |
| [GaussianMixture.lean](Papers/arxiv_2608_23960/GaussianMixture.lean) | Section 4.1 | `gaussDiscriminant`, `gaussPosterior`, `marginalDensity_gaussJointDensity_eq_gaussianMixturePDFReal`, `symGaussScore`, `symGaussEntropySens_eq`, `symGaussMixLaw`, `symGaussICC_eq`, `symGaussICC_eq_add_symGaussICCMiss`, `exists_symGaussExpectedMissingRate_eq`, `symGaussIMCAR_lt_symGaussIObs_iff` |
| [GaussianMixtureBridge.lean](Papers/arxiv_2608_23960/GaussianMixtureBridge.lean) | Sections 4.1 & 4.3 | `symGaussJointLaw`, `symGaussJointLaw_integral_mInd`, `symGauss_ahfockMcLachlan_decomp_sigmoid`, `scoreOuterMatrix_obsScore_symGaussJointLaw_eq_symGaussIObs`, `symGaussICCMiss_sectionFourExample_lt_reported`, `symGaussIMCAR_sectionFourExample_ge_eighth`, `budget_constraint_eq`, `budgetTotalSample_mono_gamma`, `budgetLabeledSample_anti_gamma` |

## Building

From the repository root:

```bash
lake build
```
