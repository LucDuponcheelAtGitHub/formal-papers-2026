# Gaussian Critical-Threshold Instability in Real Phase Retrieval (`arXiv:2609.28198`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gaussian Critical-Threshold Instability in Real Phase Retrieval*
- **Author(s)**: Christian E. Häggblom
- **Copyright**: Copyright © 2026 Christian E. Häggblom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.28198 (`arXiv:2609.28198v1`); arXiv math.PR (2026-09-23)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package is a complete, `sorry`-free Lean 4 formalization of Christian E. Häggblom's *Gaussian Critical-Threshold Instability in Real Phase Retrieval* (`arXiv:2609.28198`). Every compiled definition, lemma, proposition, theorem, and corollary in `main.tex` (Sections 2–9 and Appendices A–D) is proved directly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

Reusable paper-independent random-matrix foundations developed alongside this formalization are placed in five `PaperLib` leaf modules:

- `PaperLib.Probability.RandomMatrix.InverseWishartMoments`: explicit inverse-Wishart trace moments and second-moment bounds (`E[tr((C Cᵀ)⁻¹)]`, `E[(tr((C Cᵀ)⁻¹))²]`, `Var(tr((C Cᵀ)⁻¹))`, and `E[tr((C Cᵀ)⁻²)]`).
- `PaperLib.Probability.RandomMatrix.WishartJointChart`: joint Wishart eigenvalue density chart on ordered positive reals.
- `PaperLib.Probability.RandomMatrix.WishartSecondEigenvalue`: second-smallest singular value hard-edge bounds for square Gaussian matrices (`O(r⁴)` and `O(r³)`).
- `PaperLib.Probability.RandomMatrix.GaussianMatrixGram`: Gaussian Gram-matrix positive-definiteness a.e., rotational invariance, and orthogonal left-factorization (`rowOrthoLeft`).
- `PaperLib.Probability.RandomMatrix.GaussianMatrixSVD`: Haar-orthogonal SVD law for square standard Gaussian matrices and least singular value hard-edge density/moments.

## Module Structure

- `Papers/arxiv_2609_28198.lean`: umbrella module re-exporting all paper modules.
- `Papers/arxiv_2609_28198/Defs.lean`: shared definitions (`rowSubmatrix`, `sigmaMin`, `IsFullSpark`, `omega`, `phaselessMap`, `quotientDist`, `lowerLipschitz`, `upperLipschitz`, `deltaParam`, `condNumber`, `maxRowNorm`, `K_M`, `badMinorEvent`, `badMinorCount`, `overlapCount`, `singleMinorProb`, `condBadCompletionProb`, `pairOverlapProb`, `muRect`, `gammaCoeff`, `haarSphereMeasure`, `haarRowNormMean`, `inverseTailProb`, `centralOverlapSet`, `thetaCoeff`).
- `Papers/arxiv_2609_28198/CriticalThreshold.lean`: Section 2 (full spark, Balan–Wang lower/upper Lipschitz formulas) and Section 3 (row-addition monotonicity, critical-threshold reduction, Gaussian a.e. full spark, and non-vacuity witness `fullSparkWitness_critical_threshold`).
- `Papers/arxiv_2609_28198/RectHardEdge.lean`: Appendix B and Section 6.1 (rectangular Gaussian hard-edge tail, central inverse-operator moments, row-conditioned factor moments, and truncated inverse moments).
- `Papers/arxiv_2609_28198/SquareHardEdge.lean`: Appendix A (square Gaussian hard-edge package, uniform square hard-edge scaling, triangular-array asymptotic, and two-sided square tail).
- `Papers/arxiv_2609_28198/Combinatorics.lean`: Sections 4–5, 7, 9.3, and Appendices C–D (first/second-moment overlap decomposition, variance profile bound, central binomial asymptotics, hypergeometric Chernoff tail, overlap summation, and inverse-Wishart trace concentration).
- `Papers/arxiv_2609_28198/OverlapProfile.lean`: Section 6.2 and Section 8 (block inverse implication, conditional small-ball estimate, overlap profile bound, row-norm concentration, and positive-probability Gaussian instability).
- `Papers/arxiv_2609_28198/InverseTailAsymptotic.lean`: Section 9.1 (uniform specialized inverse-tail asymptotic, quantitative threshold-shift stability, and random-threshold inverse-tail corollary).
- `Papers/arxiv_2609_28198/ThetaConcentration.lean`: Section 9.3 (Gaussian quadratic-form variance and `L²` concentration of `Θ_{M,s}(C)` around `1`).
- `Papers/arxiv_2609_28198/CentralLinearization.lean`: Sections 9.2 and 9.4 (conditional linearization of `q_C(t_M)` and central-overlap asymptotic independence).
- `Papers/arxiv_2609_28198/HighProbability.lean`: Section 9.5 (high-probability Gaussian instability theorem, typical exponential rate corollary, and concrete non-vacuity witness `high_probability_witness`).

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2609_28198.*`) | Module |
|---|---|---|
| Sec. 2, Def. (Full spark) | `IsFullSpark`, `isFullSpark_iff_forall_det_isUnit`, `isFullSpark_iff_forall_rank` | `Defs.lean`, `CriticalThreshold.lean` |
| Sec. 2, Thm. (Balan–Wang lower Lipschitz formula) | `upperLipschitz_eq_spectralNorm`, `lowerLipschitz_eq_deltaParam`, `condNumber_eq_spectralNorm_div_deltaParam` | `CriticalThreshold.lean` |
| Sec. 3, Lem. (Monotonicity under adding rows) | `gram_rowSubmatrix_sub_eq`, `posSemidef_gram_rowSubmatrix_sub`, `sigmaMin_rowSubmatrix_mono` | `CriticalThreshold.lean` |
| Sec. 3, Thm. (Critical-threshold reduction) | `critical_threshold_reduction`, `condNumber_eq_spectralNorm_div_omega`, `ae_isFullSpark_stdGaussianMatrix` | `CriticalThreshold.lean` |
| Secs. 4–5 (First/second moment & variance profile) | `integral_badMinorCount_eq`, `integral_badMinorCount_sq_eq`, `variance_badMinorCount_le` | `Combinatorics.lean` |
| Sec. 6.1, Lem. (`eq:rect-tail`) & App. B, Lem. (`lem:rectangular-gaussian-hard-edge`) | `rectangular_gaussian_hard_edge` | `RectHardEdge.lean` |
| Sec. 6.1, Lem. (`eq:inverse-moment`, `eq:inverse-moment-s1`) & App. B, Lem. (`lem:rectangular-truncated-inverse-moments`) | `truncated_inverse_moment` | `RectHardEdge.lean` |
| Sec. 6.2, Lem. (`eq:block-implication`) | `block_inverse_implication` | `OverlapProfile.lean` |
| Sec. 6.2, Lem. (`eq:conditional-qC`) | `conditional_small_ball` | `OverlapProfile.lean` |
| Sec. 6.2, Prop. (`prop:overlap-profile-bound`) | `overlap_profile_bound` | `OverlapProfile.lean` |
| Sec. 7, Lem. (`eq:comb-sum`, `eq:s1-negligible`) | `overlap_summation_main`, `overlap_summation_s1_negligible` | `Combinatorics.lean` |
| Sec. 8, Thm. (`eq:gaussian-theorem-omega`, `eq:gaussian-theorem-normalized`) | `positive_probability_gaussian_instability` | `OverlapProfile.lean` |
| Sec. 9.1, Lem. (`lem:specialized-inverse-tail`) | `uniform_specialized_inverse_tail` | `InverseTailAsymptotic.lean` |
| Sec. 9.1, Lem. (`lem:inverse-tail-threshold-shift`) | `inverse_tail_threshold_shift` | `InverseTailAsymptotic.lean` |
| Sec. 9.1, Cor. (`cor:random-threshold-inverse-tail`) | `random_threshold_inverse_tail` | `InverseTailAsymptotic.lean` |
| Sec. 9.2, Lem. (`lem:conditional-linearization`) | `conditional_linearization` | `CentralLinearization.lean` |
| Sec. 9.3, Lem. (`lem:inverse-wishart-concentration`) & App. C | `inverse_wishart_trace_concentration` | `Combinatorics.lean` |
| Sec. 9.3, Lem. (`lem:theta-concentration`) | `theta_concentration`, `theta_variance_tendsto_zero` | `ThetaConcentration.lean` |
| Sec. 9.4, Prop. (`prop:central-asymptotic-independence`) | `central_asymptotic_independence` | `CentralLinearization.lean` |
| Sec. 9.5, Thm. (`thm:high-probability-gaussian-instability`) | `high_probability_gaussian_instability`, `high_probability_gaussian_instability_omega` | `HighProbability.lean` |
| Sec. 9.5, Cor. (`cor:typical-exponential-rate`) | `typical_exponential_rate`, `typical_exponential_rate_envelope` | `HighProbability.lean` |
| App. A, Lem. (`lem:square-hard-edge-package`) | `square_hard_edge_haar_svd`, `square_hard_edge_upper`, `square_hard_edge_expansion`, `tendsto_gammaCoeff_div_sqrt`, `square_second_singular_value_r4`, `square_second_singular_value_r3` | `SquareHardEdge.lean` |
| App. A, Cor. (`cor:uniform-square-hard-edge-scaling`) & `eq:square-tail` | `uniform_square_hard_edge_scaling`, `triangular_square_hard_edge`, `square_tail_two_sided` | `SquareHardEdge.lean` |
| App. B, Cor. (`cor:central-inverse-operator-moments`) | `central_inverse_operator_moments` | `RectHardEdge.lean` |
| App. B, Cor. (`cor:row-conditioned-factor-moments`) | `row_conditioned_factor_moments` | `RectHardEdge.lean` |
| App. D (Hypergeometric overlap tails) | `hypergeometric_overlap_chernoff`, `tendsto_noncentral_weighted_overlap_sum` | `Combinatorics.lean` |

## Formalization Notes

None.
