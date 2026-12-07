# The Catastrophic Failure of The k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It (`arXiv:2602.09936v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, theorems, corollaries, remarks, and Appendix A background in `arXiv:2602.09936v1`. All declarations reside inside `namespace Papers.arxiv_2602_09936`.

## Formalization Notes

All items below concern compiled LaTeX statements in `main.tex` (`arXiv:2602.09936v1`) where the literal statement omits a scaling parameter. Each item has a formal counterexample and adjusted formulation proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2602_09936/StandardResults.lean`.

### 1. Gaussian Quadratic MGF Missing Variance Factor (`main.tex:832-838`)

- **Compiled statement (`Appendix A`, `main.tex:832-838`)**: For $X \sim \mathcal{N}(0, \sigma^2)$ and $-\infty < t < 1/2$, the text states
  $$\mathbb{E}\bigl(\exp(t X^2)\bigr) = \frac{1}{\sqrt{1 - 2t}}.$$
- **Note**: Both the formula and the threshold $t < 1/2$ omit the variance $\sigma^2$ (the stated identity corresponds to $\sigma = 1$).
- **Formal counterexample**: `Papers.arxiv_2602_09936.erratum_gaussian_sq_mgf_counterexample` (`Papers/arxiv_2602_09936/StandardResults.lean`) exhibits $\sigma = 2$ and $t = -1 < 1/2$ (where $\exp(t X^2)$ is integrable and both sides are finite), proving
  $$\mathbb{E}\bigl(\exp(-X^2)\bigr) = \frac{1}{3} \neq \frac{1}{\sqrt{3}}.$$
- **Formalization**: `Papers.arxiv_2602_09936.integrable_exp_mul_sq_gaussianReal` and `Papers.arxiv_2602_09936.mgf_sq_gaussianReal` prove integrability and $\mathbb{E}[\exp(t X^2)] = (1 - 2 t \sigma^2)^{-1/2}$ under the sharp domain condition $2 t \sigma^2 < 1$.

### 2. Scaled $\chi^2_d$ MGF Missing Scale Parameter (`eq:chi2:mgf`, `main.tex:851-857`)

- **Compiled statement (`Appendix A`, `eq:chi2:mgf`, `main.tex:851-857`)**: For $X \sim a \chi^2_d$ and $t < 1/2$, the text states
  $$M_X(t) = \mathbb{E}\bigl(\exp(t X)\bigr) = (1 - 2t)^{-d/2}.$$
- **Note**: Both the MGF formula and the threshold $t < 1/2$ omit the scale factor $a$ (they hold for $a = 1$, whereas the paper's proof of Lemma 3.3 at `main.tex:1089-1093` itself uses the properly scaled form $(1 - 2 a t)^{-d/2}$ under $2 a t < 1$).
- **Formal counterexample**: `Papers.arxiv_2602_09936.erratum_chiSquared_mgf_counterexample` (`Papers/arxiv_2602_09936/StandardResults.lean`) exhibits $a = 2$, $d = 1$, and $t = -1 < 1/2$ (where $\exp(t X)$ is integrable and both sides are finite), proving
  $$\mathbb{E}\bigl(\exp(-X)\bigr) = 5^{-1/2} \neq 3^{-1/2}.$$
- **Formalization**: `Papers.arxiv_2602_09936.integrable_exp_mul_scaled_chiSquared` and `Papers.arxiv_2602_09936.mgf_scaled_chiSquared` prove integrability and $M_X(t) = (1 - 2 a t)^{-d/2}$ under the sharp condition $2 a t < 1$. Because Lemma 3.3 already applies the scaled form, all downstream proofs in Section 3 and Appendices C–D go through without modification.

## Source & Attribution

- **Title**: *The Catastrophic Failure of The k-Means Algorithm in High Dimensions, and How Hartigan's Algorithm Avoids It*
- **Author(s)**: Roy R. Lederman, David Silva-Sánchez, Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory
- **Copyright**: Copyright © 2026 Roy R. Lederman, David Silva-Sánchez, Ziling Chen, Gilles Mordant, Amnon Balanov, Tamir Bendory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09936 (`arXiv:2602.09936v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical results**: All formal definitions, algorithmic properties, analytical lemmas, main fixed-point theorems, asymptotic expansions, and Appendix A background facts and metrics from `main.tex` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or `sorry`.
- **Repaired source discrepancies**: Two Appendix A moment-generating function formulas (`main.tex:832-838` and `eq:chi2:mgf` at `main.tex:851-857`) omit the variance/scale parameter from both the MGF expression and its domain bound; formal counterexamples (`erratum_gaussian_sq_mgf_counterexample`, `erratum_chiSquared_mgf_counterexample`) and adjusted formulations are documented in `## Formalization Notes` and proved in `StandardResults.lean`.
- **Informal summary Theorem 1.1**: Theorem 1.1 (`main.tex:195-218`) is explicitly presented as an abridged informal overview omitting nuances from Corollaries 3.8 and 3.12 (notably the $n^{-1}$ and $R^\star$ factors inside $\rho_h$). `MainTheoremsAndWitnesses.lean` formalizes the exact rigorous finite-sample bounds (`lloyd_high_noise_prob_not_all_fixed_le`, `hartigan_high_noise_prob_exists_incorrect_fixed_le`) and asymptotic regimes (`lloyd_high_noise_tendsto_one` for $d / n^3 \to \infty$; `hartigan_high_noise_tendsto_zero` for $d / (n^3 (3 + \sigma^2)^2) \to \infty$ with $R^\star \ge r_0 > 0$).
- **Empirical experiments**: Numerical benchmarks, figures (Figures 1–9), and dataset tables (Section 4, Table 1, Appendices E–F.5) are empirical experiments outside formal theorem scope; the analytical definitions used in reporting those experiments (Wilson confidence intervals and Normalized Mutual Information) are formalized in `StandardResults.lean`.

## Module Map

All modules are re-exported by `Papers/arxiv_2602_09936.lean`:

1. `Papers/arxiv_2602_09936/Defs.lean`: Two-component isotropic Gaussian mixture model (`IsTwoClusterGMM`, `IsRandomClassTwoClusterGMM`, `gmmSample`), bipartition clusters and empirical centroids (`cluster`, `clusterCentroid`), $k$-means objective (`kmeansWCSS`), class proportions and purity (`classProportion`, `minClassProportion`, `clusterPurity`), partition correctness (`IsCorrectBipartition`, `exists_mixed_sample_of_not_correct`), and $q$-approximately balanced partitions (`IsApproxBalanced`).
2. `Papers/arxiv_2602_09936/Algorithms.lean`: Lloyd's batch update and fixed points (`lloydAssignPoint`, `lloydStep`, `lloydIterate`, `IsLloydFixedPoint`, `kmeansWCSS_lloydStep_le`), Hartigan's weighted distance and 1-swap update (`hartiganWeightedDistSq`, `hartiganMovePoint`, `IsHartiganFixedPoint`), exact 1-swap WCSS change (`kmeansWCSS_hartiganMovePoint_sub`, `isHartiganFixedPoint_iff_wcss_le`), and inclusion of Hartigan fixed points inside Lloyd fixed points (`isLloydFixedPoint_of_isHartiganFixedPoint`).
3. `Papers/arxiv_2602_09936/StandardResults.lean`: Appendix A (`sec:standard_results`) statistical facts and metrics—Gaussian affine sums (`hasLaw_affine_add_gaussianReal`), Cochran's theorem special case (`hasLaw_norm_sq_multivariateGaussian`), Gaussian quadratic and scaled $\chi^2_d$ MGF counterexamples and repairs, Markov/Cauchy–Schwarz/Chebyshev/Hoeffding inequalities, finite union bound (`union_bound_prob`), uniform bipartition binomial laws and Hoeffding counting (`uniformPartitionMeasure`, `hasLaw_cluster_card_uniform`, `prob_cluster_card_abs_sub_ge`, `card_approx_unbalanced_le`), Wilson confidence interval (`wilsonCenter`, `wilsonWidth`, `wilsonInterval`), and discrete Normalized Mutual Information (`discreteMutualInfo`, `normalizedMutualInfo`).
4. `Papers/arxiv_2602_09936/ChiBoundsAndDistances.lean`: Chernoff exponential tail bound for differences of scaled $\chi^2_d$ random variables (`chiBoundRho`, `chiSquared_diff_tail_bound`), exact centroid-difference decompositions and scaled $\chi^2_d$ laws (`hasLaw_norm_sq_sub_clusterCentroid_cur`, `hasLaw_norm_sq_sub_clusterCentroid_alt`), and extremal purity bounds (`alphaCur_le_omegaCur`, `omegaAlt_le_alphaAlt`).
5. `Papers/arxiv_2602_09936/LloydFailure.lean`: Single-sample reassignment bound (`lloydSigmaThreshold`, `lloydRho`, `lloyd_single_sample_prob_le`), uniform bound over $q$-approximately balanced partitions (`lloydTypicalSigma`, `lloydTypicalRho`, `lloyd_approxBalanced_single_sample_prob_le`), large-$n$ asymptotic expansions (`lloydTypicalSigma_sq_isBigO`, `lloydTypicalRho_isBigO`), growing-$q$ concentration (`isApproxBalanced_of_abs_sub_half_lt`, `card_small_cluster_partitions_le`, `tendsto_prob_isApproxBalanced_of_growing`), and union bounds over fixed and random ground-truth labels (`lloyd_exists_not_fixed_approxBalanced_prob_le`, `lloyd_exists_not_fixed_approxBalanced_prob_le_random`).
6. `Papers/arxiv_2602_09936/HartiganAvoidance.lean`: Weighted distance laws (`hasLaw_hartiganWeightedDistSq_other`, `hasLaw_hartiganWeightedDistSq_self`), noise-canceling expected difference (`integral_hartiganWeightedDistSq_sub_eq`), single-sample and per-partition stagnation bounds (`hartiganRho`, `hartigan_single_sample_prob_le`, `hartigan_fixedPoint_prob_le_of_purity`), uniform bound (`hartiganUniformRho`, `hartigan_fixedPoint_prob_le_of_not_correct`), and union bound over all nonempty incorrect partitions (`hartigan_exists_incorrect_fixedPoint_prob_le`).
7. `Papers/arxiv_2602_09936/MainTheoremsAndWitnesses.lean`: Rigorous Theorem 1.1 counterparts (`lloyd_high_noise_prob_not_all_fixed_le`, `lloyd_high_noise_prob_not_all_fixed_le_of_two_mul`, `lloyd_high_noise_tendsto_one`, `hartigan_high_noise_prob_exists_incorrect_fixed_le`, `hartigan_high_noise_tendsto_zero`), centroid-initialization stagnation and Hartigan correctness consequences (`lloyd_centroidInit_stagnates_prob_ge`, `hartigan_all_fixedPoints_correct_prob_ge`, `hartigan_exists_incorrect_fixedPoint_prob_le_random`), canonical GMM probability spaces (`gmmMeasure`, `isTwoClusterGMM_canonical`, `randomGmmMeasure`, `isRandomClassTwoClusterGMM_canonical`), and joint non-vacuity witnesses (`exists_joint_lloyd_and_hartigan_witness`, `exists_joint_high_probability_witness`, `exists_randomClass_gmm_witness`).
