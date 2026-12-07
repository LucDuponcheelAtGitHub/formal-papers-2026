# Formalization of `arXiv:2610.05621v1`: Exact Finite-Sample Bias, Variance, and MSE of NSIIs under Gamma Mixture Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Roberto Vila and Felipe Quintino, *"Exact finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under Gamma mixture models"* (`arXiv:2610.05621v1`). All definitions, theorems, lemmas, propositions, corollaries, remarks, and Tables 1–2 are proved in `namespace Papers.arxiv_2610_05621` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Exact finite-sample bias, variance, and MSE of normalized scale-invariant inequality indices under Gamma mixture models*
- **Author(s)**: Roberto Vila, Felipe Quintino
- **Copyright**: Copyright © 2026 Roberto Vila, Felipe Quintino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05621 (`arXiv:2610.05621v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and Tables 1–2 in Sections 1–3 of `NPRI_paper.tex` (`arXiv:2610.05621v1`) are formalized faithfully on canonical carriers under standard Lean axioms.

## Scope

- **Formalized scope**: Sections 1–3 of `NPRI_paper.tex` (`arXiv:2610.05621v1`), including the finite Gamma mixture model with common rate parameter (Eq. (1)), the latent stochastic sum representation (Section 2.1), the NSII framework (Eq. (2)), the $U$-statistic estimator (Eqs. (3)–(4)), the Gamma–Dirichlet mixture representation (Lemma 2.1, Eq. (5)), population and finite-sample expectation/bias formulas (Proposition 2.2 / Eq. (6), Theorem 2.3, Corollary 2.4), Remark 2.5 (Section 2.3, covariance–Jensen decomposition), Corollary 2.6 (single-Gamma exact unbiasedness), Table 1 (11 indices), Table 2 (11 Dirichlet expectation formulas), strong consistency (Theorem 2.7), asymptotic normality (Theorem 2.8), asymptotic unbiasedness (Corollary 2.9), and exact finite-sample second moment, variance, and MSE (Eq. (7), Proposition 3.1, Eq. (8), Remark 3.2, Theorem 3.3, Corollary 3.4, Corollary 3.5, Remark 3.6), together with explicit non-vacuous Gamma mixture, bias-sign, and Linear OS witnesses.
- **Simulation and concluding sections**: Section 4 (*Simulation study*, empirical Monte Carlo simulations, numerical tables/figures, and numerical illustrations for Gamma mixtures with non-identical rate parameters in Section 4.4) and Section 5 (*Concluding remarks*) contain empirical simulations and concluding discussion without mathematical theorems or proofs.

## Module Map

- `Papers/arxiv_2610_05621.lean` — Root entry module re-exporting all submodules below.
- `Papers/arxiv_2610_05621/Defs.lean` — Finite Gamma mixture parameters and measures (`IsGammaMixtureParams`, `gammaMixturePDFReal`, `gammaMixtureMeasure`), latent categorical–Gamma coupling and stochastic sum representation (`latentGammaPairMeasure`, `IsLatentGammaMixtureSample`, `IsGammaMixtureSample`, `hasLaw_pair_sum_ite_gamma`, `hasLaw_sum_ite_gamma_eq_gammaMixtureMeasure`, `isLatentGammaMixtureSample_of_sum_ite_gamma`), NSII generator class (`IsNSIIGenerator`, `nsiiConst`, `posSymKernel` over `Real.openPosOrthant`), population NSII (`nsii`) and basic properties (`nsii_nonneg`, `nsii_le_one`, `nsii_dirac_eq_zero`, `nsii_map_ae_const_eq_zero`, `nsii_map_const_mul`), $U$-statistic estimator (`uStat`, `sampleMean` via `ProbabilityTheory.sampleMean`, `nsiiEstimator`), bias/MSE, and `dirichletExpectation`.
- `Papers/arxiv_2610_05621/GammaDirichlet.lean` — Conditional Gamma–Dirichlet mixture representation (Lemma 2.1, Eq. (5)), law of total expectation over latent mixture assignments, and Dirichlet subvector aggregation/scaling for degree-$p$ positive-homogeneous measurable kernels.
- `Papers/arxiv_2610_05621/PopulationAndBias.lean` — Dirichlet mixture formula for $I(g)$ (Proposition 2.2, Eq. (6)), exact finite-sample expectation (Theorem 2.3) and bias (Corollary 2.4), covariance–Jensen decomposition (Remark 2.5, Section 2.3), and single-Gamma exact unbiasedness (Corollary 2.6).
- `Papers/arxiv_2610_05621/TableIndices.lean` — All 11 Table 1 NSII kernels (`giniKernel` through `minKernel`), verification of `IsNSIIGenerator`, exact sharp normalizing constants `nsiiConst`, simplified population formulas, the `ProbabilityTheory.giniIndex` bridge (`nsii_giniKernel_eq_giniIndex`), and `exists_linearOSKernel_witness`.
- `Papers/arxiv_2610_05621/DirichletTables.lean` — All 11 Table 2 Dirichlet expectation formulas using canonical `Real.incompleteBeta`, and non-degenerate 2-component Gamma mixture witnesses (`exists_gammaMixture_gini_witness`, `exists_gammaMixture_bias_pos_and_neg_witness`).
- `Papers/arxiv_2610_05621/Asymptotics.lean` — Strong consistency (Theorem 2.7), conditional-expectation projection and asymptotic normality (Theorem 2.8), and asymptotic unbiasedness (Corollary 2.9).
- `Papers/arxiv_2610_05621/VarianceAndMSE.lean` — Overlap embeddings (`overlapOrderEmb`, `overlapSubOrderEmb`), second-moment functional $H_q$ (Eq. (7)), second-moment formula (Proposition 3.1), Dirichlet mixture form (Eq. (8)) and simplex chart integral (Remark 3.2), exact variance (Theorem 3.3) and MSE (Corollary 3.4), single-Gamma specialization (Corollary 3.5), and the $m = n$ reduction (Remark 3.6).

## Canonical Shared Carriers Reused

- Positive orthant, sample mean, incomplete beta, and Gini index: `Real.openPosOrthant`, `ProbabilityTheory.sampleMean`, `Real.incompleteBeta`, `ProbabilityTheory.giniIndex`.
- Simplex weights & categorical/Gamma/Dirichlet/Beta/mixture measures: `Convexity.StdSimplex`, `TauCeti.Probability.categoricalMeasure`, `ProbabilityTheory.gammaMeasure`, `TauCeti.Probability.finiteMixtureMeasure`, `TauCeti.Probability.dirichletMeasure`, `dirichletNormalize`, `dirichletChartPDFReal`, `ProbabilityTheory.map_restrict_dirichletMeasure_factorization`, `ProbabilityTheory.betaMeasure`, `TauCeti.regularizedIncompleteBeta`, `Real.digamma`, `TauCeti.orderStatistic`.
- $U$-statistics & asymptotic theorems: `ProbabilityTheory.empiricalUStat`, `ProbabilityTheory.orderedUStatistic`, `ProbabilityTheory.tendstoInDistribution_orderedUStatistic_score_pair`, `ProbabilityTheory.tendstoInDistribution_smul_sub_gaussianReal_of_hasFDerivAt`, `ProbabilityTheory.strong_law_ae_real`.

## Theorem Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2610_05621`.

| Paper Reference (`NPRI_paper.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Eq. (1), latent model (Section 2.1) | `IsGammaMixtureParams`, `gammaMixturePDFReal`, `gammaMixtureMeasure`, `latentGammaPairMeasure`, `IsLatentGammaMixtureSample`, `IsGammaMixtureSample`, `hasLaw_pair_sum_ite_gamma`, `hasLaw_sum_ite_gamma_eq_gammaMixtureMeasure`, `isLatentGammaMixtureSample_of_sum_ite_gamma`, `integral_id_gammaMixtureMeasure` | `Defs.lean` |
| Conditions `(A1)`–`(A2)`, Eq. (2), scale invariance & bounds | `nsiiConst`, `IsNSIIGenerator`, `nsii`, `nsii_nonneg`, `nsii_le_one`, `nsii_dirac_eq_zero`, `nsii_map_ae_const_eq_zero`, `nsii_map_const_mul` | `Defs.lean` |
| Eqs. (3)–(4) | `uStat`, `sampleMean`, `nsiiEstimator`, `nsiiEstimator_eq_uStat_dirichletNormalize`, `nsiiEstimator_mem_Icc` | `Defs.lean` |
| Lemma 2.1, Eq. (5) | `hasLaw_pi_cond_latentGammaMixture`, `gammaDirichlet_mixture_rep`, `gammaDirichlet_mixture_rep_sample`, `dirichlet_subvector_integral_pow` | `GammaDirichlet.lean` |
| Proposition 2.2, Eq. (6) | `nsii_eq_dirichlet_mixture` | `PopulationAndBias.lean` |
| Theorem 2.3 | `integral_nsiiEstimator_eq` | `PopulationAndBias.lean` |
| Corollary 2.4 | `nsiiEstimatorBias_eq` | `PopulationAndBias.lean` |
| Remark 2.5 (Section 2.3, covariance–Jensen decomposition & sign indeterminacy) | `jensen_inv_sum_alpha_ge`, `nsiiEstimatorBias_cov_decomposition`, `exists_gammaMixture_gini_witness`, `exists_gammaMixture_bias_pos_and_neg_witness` | `PopulationAndBias.lean`, `DirichletTables.lean` |
| Corollary 2.6 (single-Gamma exact unbiasedness) | `integral_nsiiEstimator_gamma_eq`, `nsiiEstimatorBias_gamma_eq_zero`, `integral_nsiiEstimator_singleGamma_eq`, `nsiiEstimatorBias_singleGamma_eq_zero` | `PopulationAndBias.lean` |
| Table 1 (11 NSIIs) | `giniKernel` through `minKernel` (`isNSIIGenerator_*`, `nsiiConst_*`, `nsii_*_eq`, `nsii_giniKernel_eq_giniIndex`, `exists_linearOSKernel_witness`) | `TableIndices.lean` |
| Table 2 (11 Dirichlet expectation formulas) | `dirichletExpectation_giniKernel` through `dirichletExpectation_minKernel` (using `Real.incompleteBeta`) | `DirichletTables.lean` |
| Theorem 2.7 | `nsiiEstimator_tendsto_ae` | `Asymptotics.lean` |
| Theorem 2.8 | `condMeanProj`, `condExp_nsiiGenerator_ae_eq`, `variance_condExp_nsiiGenerator_eq`, `covariance_condExp_nsiiGenerator_eq`, `nsiiAsymptoticVar_nonneg`, `nsiiEstimator_tendstoInDistribution_gaussianReal`, `nsiiEstimator_tendstoInDistribution_gaussianReal_condExp` | `Asymptotics.lean` |
| Corollary 2.9 | `nsiiEstimatorBias_tendsto_zero` | `Asymptotics.lean` |
| Eq. (7) | `overlapOrderEmb`, `overlapSubOrderEmb`, `overlapSecondMoment`, `hqMoment`, `overlapSecondMoment_eq_hqMoment` | `VarianceAndMSE.lean` |
| Proposition 3.1 | `second_moment_nsiiEstimator_eq` | `VarianceAndMSE.lean` |
| Eq. (8), Remark 3.2 | `hqMoment_eq_mixture`, `dirichletExpectation_overlap_eq_integral` | `VarianceAndMSE.lean` |
| Theorem 3.3 | `memLp_two_nsiiEstimator`, `variance_nsiiEstimator_eq` | `VarianceAndMSE.lean` |
| Corollary 3.4 | `nsiiEstimatorMSE_eq_variance_add_bias_sq`, `nsiiEstimatorMSE_eq` | `VarianceAndMSE.lean` |
| Corollary 3.5, Remark 3.6 | `variance_nsiiEstimator_gamma_eq`, `nsiiEstimatorMSE_gamma_eq`, `variance_nsiiEstimator_singleGamma_eq`, `nsiiEstimatorMSE_singleGamma_eq`, `variance_nsiiEstimator_gamma_eq_self`, `variance_nsiiEstimator_singleGamma_eq_self` | `VarianceAndMSE.lean` |
