# Discrete Time-Multidimensional Renewal Theory and Applications (`arXiv:2606.31455`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leonidas Kordalis and Samis Trevezas, *"Discrete time-multidimensional
renewal theory and applications"* (`arXiv:2606.31455`, staged `2026-06-30`). All declarations reside
in `namespace Papers.arxiv_2606_31455` and all proofs depend strictly on **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled mathematical definitions, propositions, lemmas, theorems, corollaries, examples, and
appendices in `main.tex` (`arXiv:2606.31455`, staged `2026-06-30`)
were verified consistent under their standing assumptions.

- **Marginal count covariance (Proposition 3.3 in `main.tex`, `RenewalProjections.lean`)**:
  The paper states the bivariate marginal count covariance identity for distinct coordinate indices
  $u \neq v$. The Lean theorems `integral_mul_marginalCount_eq`, `covariance_marginalCount_eq`, and
  `covariance_marginalCount_canonical_eq` are formalized cleanly without the $u \neq v$ hypothesis
  and therefore hold for all $u, v : \mathrm{Fin}\, d$ (recovering the single-coordinate second
  moment and variance when $u = v$). The bivariate joint renewal function projection lemma
  `pairRenewalFunc_eq_projRenewalFunc` is provided separately under $u \neq v$.

## Source & Attribution

- **Title**: *Discrete time-multidimensional renewal theory and applications*
- **Author(s)**: Leonidas Kordalis, Samis Trevezas
- **Copyright**: Copyright © 2026 Leonidas Kordalis, Samis Trevezas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31455v1 (`arXiv:2606.31455v1`, staged `2026-06-30`);
  arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

This formalization covers every mathematical definition, proposition, lemma, theorem, corollary,
example, remark, and appendix in `main.tex` (`arXiv:2606.31455`)
under standard Lean axioms:

- **Section 2 & Appendix C (`Convolution.lean`, `Fourier.lean`)**: The multi-index Cauchy
  convolution algebra on $\mathbb{N}^d \to \mathbb{R}$ identified with `MvPowerSeries (Fin d) ℝ`,
  invertibility iff $a(0_d) \neq 0$, explicit geometric-sum and componentwise recursive inverse
  formulas, summation/difference kernels $s_d$ and $\delta_d$, truncated multivariate Newton
  reciprocal iteration modulo $\mathfrak{m}^{2m}$, and circular convolution / DFT inversion over
  `ZMod` (Appendix B).
- **Section 3 (`Renewal.lean`, `RenewalProjections.lean`)**: Multi-time renewal epochs $S_n$,
  counting process $N(m)$, pmf/cdf relations, the discrete multidimensional renewal equation
  $M = F + M * F$, general renewal equation $G = H + G * F$ with unique convolutional solution
  $G = H * (e_0 - F)^{(-1)}$, embedded batch-free renewal reduction ($p_0 = f(0_d) \in [0,1)$) and
  Neumann series, pgf relation, coordinate-projected marginal chains $N^{[U]}$, and marginal count
  covariance formulas (`covariance_marginalCount_eq` generalizes Proposition 3.3
  without requiring $u \neq v$, while `pairRenewalFunc_eq_projRenewalFunc` handles $u \neq v$).
- **Section 4 (`LimitTheorems.lean`)**: Directional asymptotics $m \stackrel{\lambda}{\to} \infty$,
  random-index and monotone-divergence lemmas, multivariate strong laws of large numbers for $N(m)$
  and $M(m)$, the Anscombe--Rényi random-time multivariate central limit theorem for additive
  functionals, and the unique-coordinate CLT for $N(m)$ together with non-uniqueness boundary
  remarks.
- **Section 5 (`MLE.lean`, `ExactMLE.lean`)**: Right-censored age vectors $U_m = m - S_{N(m)}$,
  upper censoring sets $A(u)$, nonparametric likelihood $L_m(g)$ and log-likelihood $\ell_m(g)$,
  complete-data empirical estimator $\widetilde{f}(x; m)$ and its finite-dimensional CLT, exact
  nonparametric MLE $\widehat{f}(x; m)$ in both $N_{A(U_m)}(m) > 0$ (unique maximizer) and
  $N_{A(U_m)}(m) = 0$ (non-unique maximizers) regimes, uniform $1/(N(m)+1)$ difference bound,
  exact MLE CLT, and round-trip reconstruction from the embedded batch-free estimator.
- **Section 6 & Appendix A (`Convolution.lean`, `ContinuousDistributions.lean`, `Distributions.lean`,
  `WarrantyAndAvailability.lean`, `ContinuousApprox.lean`, `ContinuousFGM.lean`)**: The
  $d$-dimensional binomial--multiset identity (Section 6.1); two-dimensional discrete warranty
  policies A, B, and C with cost formulas and admissibility (Section 6.2); discrete bivariate
  alternating-renewal availability equations and closed-form solutions (Section 6.3);
  continuous-time bivariate Stieltjes renewal and availability integral equations, grid cell
  discretizations $f_h$ and $M_h \le M$, diagonal SLLN $N(t,t)/t \to 1/\max\{\mu_1, \mu_2\}$,
  discrete availability approximation, FGM bivariate exponential model instantiations for
  $\rho \in \{-0.8, 0, 0.8\}$ and $(\lambda_1,\lambda_2) \in \{(1,1),(5,4),(6,7)\}$, and
  parametric Moran--Downton continuous alternating-renewal availability instantiation (Section 6.4);
  and bivariate Moran--Downton exponential, FGM exponential (wired to `Copula.fgm`), and bivariate
  discrete Weibull (BDW) distributions (Appendix A).

**Non-theorem numerical illustrations**: Section 1 is an informal introduction containing no numbered
statements. In Section 6, numerical evaluation tables (`tab:warrantyA`, `tab:warrantyB`,
`tab:warrantyC`, `tab:avail-discrete-weibull`, `tab:avail-mc`) and asymptotic log-ratio plots
(`fig:renewal-limit1`, `fig:renewal-limit2`, `fig:renewal-limit3`) illustrate specific parameter
runs of the formalized models and do not constitute mathematical theorems; all underlying
distributions, cost functionals, renewal/availability equations, and asymptotic limits are
formalized (`main.tex:2586-2605` omits the numerical parameters $(\lambda_1, \lambda_2, \rho)$ for
`tab:avail-mc`, so `ContinuousFGM.lean` instantiates the Moran--Downton continuous availability
model parametrically, and `renewal{1,2,3}.png` are absent from the staged source archive).

## Module Architecture

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Convolution.lean](Papers/arxiv_2606_31455/Convolution.lean) | Sec 2, Sec 6.1, App C | `MultiSeq`, `toMvPowerSeriesEquiv`, `conv`, `convInv`, `newtonIter`, `sum_neg_one_pow_choose_mul_prod_multichoose_eq` |
| [ContinuousDistributions.lean](Papers/arxiv_2606_31455/ContinuousDistributions.lean) | App A.1 (`def:downton-exp`, `def:fgm-exp`) | `moranDowntonDensity`, `moranDowntonMeasure`, `moranDowntonNNRealMeasure`, `fgmExpCDF`, `fgmExpDensity`, `fgmExpCDF_eq_copula_fgm`, `fgmExpMeasure`, `fgmExpNNRealMeasure` |
| [Distributions.lean](Papers/arxiv_2606_31455/Distributions.lean) | App A.2, Sec 6.2--6.3 params | `bivariateSurvival`, `bdwSurvival`, `bdwPMF`, `bivariateSurvival_bdwPMF`, `discreteWeibullPMF`, `map_fst_bdwPMF`, `bdwPMF_theta_one_eq_prod`, `warrantyBDWPMF`, `altRenewalUpBDWPMF`, `altRenewalDownBDWPMF` |
| [Fourier.lean](Papers/arxiv_2606_31455/Fourier.lean) | Sec 2 (`rem:fft-cost`), App B | `dtft`, `dtft_periodic`, `dtft_inversion`, `circConv`, `multiDFT`, `invMultiDFT`, `multiDFT_circConv`, `separableFFTWork`, `matrixMultiDFT_matrixCircConv` |
| [Renewal.lean](Papers/arxiv_2606_31455/Renewal.lean) | Sec 2 (`ex:cdf-pmf`, `ex:sums-iid`), Sec 3.1--3.4 | `renewalEpoch`, `multiCount`, `renewalFunc`, `renewalFunc_eq_renewalEq`, `IsRenewalEq`, `existsUnique_isRenewalEq`, `embeddedPMF`, `canonicalRenewalMeasure` |
| [RenewalProjections.lean](Papers/arxiv_2606_31455/RenewalProjections.lean) | Sec 3.4 (`def:marginal-renewal`, `prop:cov-marginals`) | `projVec`, `projPMF`, `projCount`, `projRenewalFunc`, `covariance_marginalCount_eq`, `pairRenewalFunc_eq_projRenewalFunc` |
| [LimitTheorems.lean](Papers/arxiv_2606_31455/LimitTheorems.lean) | Sec 4 (`lem:random-index`--`rem:nonunique`) | `IsDirection`, `TendstoAlongDir`, `ae_tendsto_multiCount_div_l1Norm`, `tendsto_renewalFunc_div_l1Norm`, `tendstoInDistribution_additiveFunc`, `tendstoInDistribution_multiCount_sub_div_sqrt`, `tendstoInDistribution_multiCount_div_sub_dirRenewalRate` |
| [MLE.lean](Papers/arxiv_2606_31455/MLE.lean) | Sec 5 (age vector, censoring, `lem:clt-ftilde`) | `ageVec`, `censorSet`, `upperTailProb`, `empCount`, `censorCount`, `npLikelihood`, `npLogLik`, `empEstimator`, `empCovMatrix`, `tendstoInDistribution_empEstimator` |
| [ExactMLE.lean](Papers/arxiv_2606_31455/ExactMLE.lean) | Sec 5 (`prop:exact-mle`, `rem:fhat-ftilde`, `thm:clt-fhat`) | `exactMLEVal`, `exactMLEPMF`, `npLikelihood_le_exactMLE`, `exists_two_maximizers_of_censorCount_eq_zero`, `abs_maximizer_sub_empEstimator_le`, `tendstoInDistribution_exactMLE`, `reconstructFromEmbeddedPMF` |
| [WarrantyAndAvailability.lean](Papers/arxiv_2606_31455/WarrantyAndAvailability.lean) | Sec 6.2--6.3 (`subsec:warranty`, `subsec:alt-renewal`) | `warrantyCost`, `warrantyCost_policyA`, `warrantyCost_policyB`, `warrantyCost_policyC`, `pointAvailability`, `pointAvailability_eq_convInv_mul`, `pointAvailability_altRenewalBDW` |
| [ContinuousApprox.lean](Papers/arxiv_2606_31455/ContinuousApprox.lean) | Sec 6.4 (`subsec:cont-approx`) | `contMultiCount`, `contRenewalFunc`, `bivStieltjesConv`, `contRenewalFunc_eq_renewalIntegral`, `gridCellPMF`, `gridRenewalFunc_le_contRenewalFunc`, `tendsto_contRenewalFunc_diag_div`, `contPointAvailability_eq_renewalIntegral`, `gridAvailabilityApprox` |
| [ContinuousFGM.lean](Papers/arxiv_2606_31455/ContinuousFGM.lean) | Sec 6.4 (FGM & Moran--Downton instantiations) | `fgmRenewalMeasure`, `contRenewalFunc_fgm_eq_renewalIntegral`, `gridRenewalFunc_fgm_step_eq_convInv_mul`, `tendsto_contRenewalFunc_diag_div_fgm_1_1`, `tendsto_contRenewalFunc_diag_div_fgm_5_4`, `tendsto_contRenewalFunc_diag_div_fgm_6_7`, `moranDowntonAltRenewalMeasure`, `contPointAvailability_moranDownton_eq_renewalIntegral`, `existsUnique_gridAvailabilityApprox_moranDownton_step` |

## Upstream Foundations Used

- **Mathlib**: `MvPowerSeries`, `PMF`, `ZMod.stdAddChar`, `StrongLaw`, `gaussianReal`,
  `multivariateGaussian`, `expMeasure`, `CramerWold`, `TendstoInDistribution`, `TendstoInMeasure`.
- **TauCeti**: `TauCeti.RingTheory.MvPowerSeries.{Basic,Convolution,Inverse}`,
  `TauCeti.Probability.Renewal.{Basic,Count,Measure,ElementaryTheorem,StrongLaw,CentralLimitTheorem}`,
  `TauCeti.Probability.Distributions.Exponential.Basic`,
  `TauCeti.Probability.Distributions.Gaussian.Affine`, `TauCeti.Probability.Independence.*`.
- **PaperLib**: `PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind` (`Real.besselI`),
  `PaperLib.Probability.CentralLimitTheorem.{AnscombeRenyi,PolyaSlutsky,MatrixSlutsky}`,
  `PaperLib.Statistics.Dependence.Copula.Basic` (`ProbabilityTheory.Copula.fgm`),
  `PaperLib.Probability.Copula.Measure` (`ProbabilityTheory.Copula.measure`, `jointCdf`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2606_31455'
```
