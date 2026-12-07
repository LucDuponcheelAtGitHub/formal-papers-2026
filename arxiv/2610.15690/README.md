# Notes on Uniform Policy Score Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Yanjie Dong (Xi'an Jiaotong University)
- **arXiv**: `arXiv:2610.15690v1` (<https://arxiv.org/abs/2610.15690>)
- **Root Lean Module**: `Papers.arxiv_2610_15690` (`Papers/arxiv_2610_15690.lean`)

## Scope

This directory formalizes all definitions, propositions, proofs, specializations, sharpness
witnesses, and comparison statements in Sections 1–6 of `arXiv:2610.15690v1` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Mathematical Overview

For a parameterized policy $\pi_W(a \mid s)$ with matrix parameter $W \in \mathbb{R}^{m \times d}$
and Frobenius-gradient score $S_W(s, a) := \nabla_W \log \pi_W(a \mid s)$, the paper establishes
uniform nuclear-norm score bounds and global operator-to-nuclear score Lipschitz continuity over the
entire unconstrained matrix parameter space $\mathbb{R}^{m \times d}$:

$$
\lVert S_W(s, a) \rVert_* \le R_\pi, \qquad
\lVert S_W(s, a) - S_{W'}(s, a) \rVert_* \le L_\pi \lVert W - W' \rVert_{\mathrm{op}},
$$

for four canonical policy parameterizations:

1. **Truncated Gaussian with a linear mean** (Section 2, Proposition 1):
   $\mu_W(s) = W\phi(s)$ with $\lVert \phi(s) \rVert_2 \le B$, fixed symmetric positive-definite
   covariance $\Sigma \succ 0$, and bounded Lebesgue-measurable support $\mathcal{A} \subset \mathbb{R}^m$
   of positive measure and Euclidean diameter $D < \infty$, yielding
   $S_W(s, a) = \Sigma^{-1}(a - m(\mu_W(s)))\phi(s)^\top$,
   $R_\pi = B D \lVert \Sigma^{-1} \rVert_{\mathrm{op}}$, and
   $L_\pi = \frac{1}{4} B^2 D^2 \lVert \Sigma^{-1} \rVert_{\mathrm{op}}^2$.
2. **Fixed-scale product Cauchy with a linear location** (Section 3, Proposition 2):
   independent coordinate Cauchy densities with fixed scales $\gamma_1, \dots, \gamma_m > 0$ and
   linear location $\mu_W(s) = W\phi(s)$ on $\mathcal{A} = \mathbb{R}^m$, yielding
   $R_\pi = B \bigl(\sum_{i=1}^m \gamma_i^{-2}\bigr)^{1/2}$ and
   $L_\pi = 2 B^2 / \min_i \gamma_i^2$.
3. **Linear-preference Boltzmann policy with bounded matrix features** (Section 4, Proposition 3):
   $\pi_W(a \mid s) \propto \exp(\langle W, F(s, a) \rangle_{\mathrm{F}} / \tau)$ with respect to a
   parameter-independent positive finite measure $\nu_s$ ($0 < \nu_s(\mathcal{A}) < \infty$),
   temperature $\tau > 0$, and measurable matrix feature $\lVert F(s, a) \rVert_* \le B$, yielding
   $S_W(s, a) = \tau^{-1}(F(s, a) - \mathbb{E}_W[F(s, A)])$,
   $R_\pi = 2 B / \tau$, and $L_\pi = B^2 / \tau^2$.
4. **Finite-action softmax with linear logits** (Section 5, Proposition 4):
   counting-measure Boltzmann specialization with $F(s, i) = e_i \phi(s)^\top$ on a finite action
   set $\mathcal{A}$ of size $K$, exploiting $\lVert e_a - p \rVert_2 \le \sqrt{2}$ and
   $\lVert \mathrm{diag}(p) - p p^\top \rVert_{\mathrm{op}} \le 1/2$ to obtain
   action-count-independent constants $R_\pi = \sqrt{2} B / \tau$ and $L_\pi = B^2 / (2 \tau^2)$.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Declarations |
| :--- | :--- | :--- |
| Section 1: The two regularity requirements & shared matrix/variance/FTC tools | `Papers/arxiv_2610_15690/Regularity.lean` | `frobeniusInner`, `rankOneMatrix`, `nuclearNorm_rankOneMatrix`, `nuclearNorm_eq_sSup_abs_frobeniusInner`, `nuclearNorm_row_eq_norm`, `l2_opNorm_row_eq_norm`, `nuclearNorm_col_eq_norm`, `l2_opNorm_col_eq_norm`, `nuclearNorm_fin_one_eq_abs`, `l2_opNorm_fin_one_eq_abs`, `HasFrobeniusGradAt`, `frobeniusGrad`, `policyScore`, `HasUniformScoreBound`, `HasScoreLipschitz`, `SatisfiesScoreRegularity`, `variance_le_sub_mul_sub_of_mem_Icc`, `variance_le_sq_div_four_of_mem_Icc`, `l2_opNorm_le_of_quadratic_bounds`, `nuclearNorm_sub_le_of_hasFDerivAt_le` |
| Section 2: Truncated Gaussian (mean-parameter moments, covariance bound, and derivatives) | `Papers/arxiv_2610_15690/TruncatedGaussianMoments.lean` | `truncGaussKernel`, `truncGaussNormalizer`, `truncGaussDensity`, `truncGaussMeasure`, `truncGaussMean`, `truncGaussCov`, `norm_sub_truncGaussMean_le`, `inner_truncGaussCov_self`, `inner_truncGaussCov_self_le`, `posSemidef_truncGaussCov`, `posSemidef_smul_one_sub_truncGaussCov`, `l2_opNorm_truncGaussCov_le`, `hasFDerivAt_truncGaussNormalizer`, `hasFDerivAt_log_truncGaussNormalizer`, `hasFDerivAt_log_truncGaussDensity`, `hasFDerivAt_truncGaussMean` |
| Section 2: Truncated Gaussian with a linear mean (Proposition 1 & scalar specialization) | `Papers/arxiv_2610_15690/TruncatedGaussian.lean` | `truncGaussLinearMean`, `truncGaussPolicyDensity`, `truncGaussMeasure_eq_cond_multivariateGaussian`, `truncGaussScoreFormula`, `policyScore_truncGaussPolicyDensity`, `hasFDerivAt_truncGaussScoreFormula`, `nuclearNorm_fderiv_truncGaussScoreFormula_le`, `truncGaussRadius`, `truncGaussLipschitzConst`, `satisfiesScoreRegularity_truncGauss`, `truncGauss_score_regularity`, `satisfiesScoreRegularity_scalar_truncGauss`, `satisfiesScoreRegularity_scalar_unitInterval_truncGauss` |
| Section 3: Product Cauchy with a linear location (Proposition 2 & specializations) | `Papers/arxiv_2610_15690/ProductCauchy.lean` | `cauchyFactor`, `cauchyFactor_eq_cauchyPDFReal`, `productCauchyDensity`, `productCauchyDensity_eq_prod_cauchyPDFReal`, `cauchyLocationScore`, `deriv_cauchyLocationScore`, `abs_deriv_cauchyLocationScore_le`, `productCauchyScoreFormula`, `policyScore_productCauchyDensity`, `hasFDerivAt_productCauchyScoreFormula`, `productCauchyRadius`, `productCauchyLipschitzConst`, `satisfiesScoreRegularity_productCauchy`, `productCauchy_score_regularity`, `satisfiesScoreRegularity_productCauchy_fin_one`, `satisfiesScoreRegularity_productCauchy_const` |
| Section 4: Boltzmann policies (Proposition 3 normalizability, log-partition derivative, score bound) | `Papers/arxiv_2610_15690/Boltzmann.lean` | `boltzmannKernel`, `boltzmannNormalizer`, `boltzmannNormalizer_bounds`, `boltzmannDensity`, `boltzmannMeasure`, `boltzmannExpectFeature`, `hasFDerivAt_boltzmannNormalizer`, `hasFrobeniusGradAt_log_boltzmannNormalizer`, `boltzmannScoreFormula`, `policyScore_boltzmannDensity`, `boltzmannRadius`, `boltzmannLipschitzConst`, `nuclearNorm_policyScore_boltzmann_le`, `hasUniformScoreBound_boltzmann` |
| Section 4 (Lipschitz, sharpness, non-normalizability, rank bound) & Section 6 (Table 1 comparison) | `Papers/arxiv_2610_15690/BoltzmannLipschitz.lean` | `boltzmannFeatureCovDir`, `hasFDerivAt_boltzmannExpectFeature`, `hasFDerivAt_boltzmannScoreFormula`, `frobeniusInner_fderiv_boltzmannScoreFormula`, `nuclearNorm_fderiv_boltzmannScoreFormula_le`, `satisfiesScoreRegularity_boltzmann`, `boltzmann_score_regularity`, `fderiv_boltzmannScoreFormula_sharpness_apply`, `nuclearNorm_fderiv_boltzmannScoreFormula_sharpness`, `lintegral_boltzmannKernel_eq_top_of_measure_univ_eq_top`, `not_integrable_boltzmannKernel_of_measure_univ_eq_top`, `boltzmann_nuclearNorm_le_sqrt_rank_mul_frobenius`, `boltzmannDensity_count_softmaxBoltzmannFeature`, `four_policy_score_regularity_comparison` |
| Section 5: Finite-action softmax with linear logits (Proposition 4 & specializations) | `Papers/arxiv_2610_15690/Softmax.lean` | `softmaxNormalizer`, `softmaxProb`, `norm_single_sub_prob_le_sqrt_two`, `softmaxJacobian`, `inner_softmaxJacobian_self_le`, `l2_opNorm_softmaxJacobian_le`, `softmaxScoreFormula`, `policyScore_softmaxProb`, `hasFDerivAt_softmaxScoreFormula`, `softmaxRadius`, `softmaxLipschitzConst`, `satisfiesScoreRegularity_softmax`, `softmax_score_regularity`, `satisfiesScoreRegularity_softmax_unique`, `l2_opNorm_softmaxJacobian_two_free_logits`, `binaryLogitScore_regularity`, `satisfiesScoreRegularity_directLogitSoftmax` |
| Canonical probability, gradient, measure, and sharpness bridges | `Papers/arxiv_2610_15690/ProbabilityBridges.lean` | `truncGaussMeasure_eq_truncatedGaussianMeasure`, `truncGaussMean_eq_integral_truncGaussMeasure`, `truncGaussCov_eq_integral_truncGaussMeasure`, `inner_truncGaussCov_self_eq_variance`, `truncGaussCov_eq_covariance`, `scalarTruncGaussVar_eq_variance`, `policyScore_scalar_truncGauss_eq_scalarTruncGaussMean`, `integral_productCauchyDensity_eq_one`, `productCauchyMeasure`, `isProbabilityMeasure_productCauchyMeasure`, `not_integrable_id_cauchyMeasure`, `not_integrable_coord_productCauchyMeasure`, `productCauchyDensity_fin_two_zero_ne_multivariateCauchyPDFReal`, `not_exists_prod_eq_multivariateCauchyPDFReal_diagonal`, `multivariateCauchyPDFReal_diagonal_ne_productCauchyDensity`, `hasFDerivAt_policyScore_productCauchy`, `boltzmannExpectFeature_eq_integral_boltzmannMeasure`, `boltzmann_scalar_variance_eq_variance`, `frobeniusInner_fderiv_boltzmannScoreFormula_eq_covariance`, `hasFDerivAt_policyScore_boltzmann`, `not_hasScoreLipschitz_boltzmannSharpness_of_lt`, `satisfiesScoreRegularity_boltzmann_col`, `satisfiesScoreRegularity_boltzmann_scalar`, `softmaxProb_eq_finset_softmax`, `hasFDerivAt_softmaxProbVec_logits`, `hasFDerivAt_policyScore_softmax`, `softmaxProb_zero_fin_two`, `binaryLogitPolicy_score_regularity` |
| Sharpness and constant separations (Sections 4–5) | `Papers/arxiv_2610_15690/Separations.lean` | `matrixFrobeniusNorm`, `not_hasScoreLipschitz_softmax_two_free_logits_of_lt`, `not_hasScoreLipschitz_softmax_two_free_logits_binaryConst`, `satisfiesScoreRegularity_boltzmann_of_frobenius_rank`, `boltzmannRankTwoFrobFeature`, `matrixFrobeniusNorm_boltzmannRankTwoFrobFeature`, `not_hasScoreLipschitz_boltzmann_frobenius_rank_two_of_lt`, `not_hasScoreLipschitz_boltzmann_frobenius_rank_two_naive` |
| Unconditional non-degenerate joint-hypothesis witnesses | `Papers/arxiv_2610_15690/Witnesses.lean` | `exists_truncGauss_score_regularity_witness`, `exists_scalar_truncGauss_score_regularity_witness`, `exists_productCauchy_score_regularity_witness`, `exists_boltzmann_score_regularity_rank_two_witness`, `exists_softmax_score_regularity_witness`, `exists_binaryLogit_score_regularity_witness`, `exists_four_policy_comparison_witness` |

## Source & Attribution

- **Title**: *Notes on Uniform Policy Score Bounds and Lipschitz Continuity for Truncated Gaussian, Product Cauchy, Boltzmann, and Softmax Policies*
- **Author(s)**: Yanjie Dong
- **Copyright**: Copyright © 2026 Yanjie Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.15690 (`arXiv:2610.15690v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
