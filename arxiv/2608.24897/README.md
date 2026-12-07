# Exact Topology of Conservative Multiplicative Cascades (`arXiv:2608.24897v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact topology of conservative multiplicative cascades: An ultrametric transfer-operator genus*
- **Author(s)**: Cristiano G. Sabiu
- **Copyright**: Copyright © 2026 Cristiano G. Sabiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24897 (`arXiv:2608.24897v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, mathematical propositions, and Result 1 in `paper1_letter.tex` (`arXiv:2608.24897v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2608_24897`. Empirical Monte Carlo plots (`fig:cascades`, `fig:digital`, `fig:width`) are not simulation pipelines; their benchmark weight vectors and exact mathematical claims (Chhabra–Jensen exactness, step-function flatness on atom-free intervals, and width-dial self-similarity / non-collapse) are formalized directly.

## Modules

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2608_24897.Model` | Sec. II.A | `cascadePermMeasure`, `cascadeMass_perm_eq_one`, `sum_children_cascadeWordWeight_eq`, `spatialMean_cascadeDensity_eq_one`, `integral_cascadeDensity_eq_one`, `covariance_log_perm_div_variance` (`-1/(n-1)`, `-1/3` for `n=4`), `covariance_canonical_indep_eq_zero` |
| `Papers.arxiv_2608_24897.Multifractal` | Sec. II.B (, Fig. 1) | `massExponent` (`\tau`), `genDimension` (`D_0`, `D_1`, `D_2`, continuity across `q=1`), `singularityExp` (`\alpha = d\tau/dq`), `singularitySpectrum` (`f(\alpha)` and escort Shannon entropy), concavity, `spectrumWidth` (`\Delta\alpha`), asymptotic `q \to \pm\infty` limits, `cascadePartitionZ_eq_pow`, `sierpinskiWeights` |
| `Papers.arxiv_2608_24897.TransferOperator` | Sec. III.B | `transferOp`, `logLaw`, `ncard_support_logLaw_le` (`O(j^{n-1})`), `psi1`, `psi2`, `phiAll`, `tailSmooth`, `pairFunctional` (`G_j`), `plaquetteFunctional` (`F_j`), multiplicative density bridge (`densityTransferOp`, `densityLaw`, `density*_exp_eq`) |
| `Papers.arxiv_2608_24897.GridUltrametric` | Sec. III.B ((b)–(c)) | `gridWordEquiv`, `grid2DWordEquiv`, `lcaDepth`, `isUltrametricDist_treeUltrametricDist`, `card_adjPair_lcaDepth_eq` (`b^k(b-1)`), `card_grid2D_horiz_lcaDepth_eq`, `card_grid2D_vert_lcaDepth_eq`, dyadic plaquette alignment partitions `(p_e^2, 2 p_e p_o, p_o^2)` |
| `Papers.arxiv_2608_24897.PrefixExpectations` | Sec. III.B & Result 1 | `prefixProj`, `integral_prefixProj`, `integral_cascadeDensity_comp`, `integral_cascadeDensity_pair_lca`, `avg_grid2D_horiz_cascadeDensity_pair`, `avg_grid2D_vert_cascadeDensity_pair`, `avg_grid2D_plaquette_cascadeDensity` |
| `Papers.arxiv_2608_24897.DigitalGenus` | Sec. III.A–B, Result 1, Sec. IV | `cubicalEuler_eq_one`, `sum_localWindowEuler_eq_cubicalEuler`, `horizPairProb_eq_vertPairProb`, `integral_cubicalEuler_excursionSet_div`, `tendsto_integral_cubicalEuler_excursionSet_sub_eulerDensity`, `eulerDensity_eq_density`, `exact_digital_genus` (Result 1), `excursionSet_eq_of_disjoint_logLaw_support`, `eulerDensity_eq_of_disjoint_logLaw_support`, `digitalBenchWeights` |
| `Papers.arxiv_2608_24897.ScalingLDP` | Sec. V.A (`\eqref{eq:tailslope}`) | `cgf_stepLogMeasure_eq`, `threshold_div_eq_deriv_cgf_iff`, `cramerRate_deriv_cgf_eq`, `singularitySpectrum_le_dim`, finite-`j` Chernoff bounds, `tendsto_inv_mul_log_oneCellProb`, `tendsto_inv_mul_log_cascadePermMeasure_lt`, `hasDerivAt_ldpTailRate` (`-q`), `tendsto_finite_diff_log_oneCellProb`, `tendsto_asympLogSlope_nhdsWithin`, `dyadicScaleWeights` |
| `Papers.arxiv_2608_24897.SelfSimilarity` | Sec. V.B, Sec. VI | `transferEulerDensity` permutation and affine equivariance, `integral_cascadeLogDensity_eq`, `variance_cascadeLogDensity_eq`, `spectrumWidth_geometricWeights`, `eulerDensity_stdThreshold_geometricWeights2D`, `image_Ioi_eulerDensity_geometricWeights2D_eq`, `sSup`/`sInf` amplitude invariance, `eulerDensity_skewedWeights2D_non_collapse` (`1/4 \ne 1/6`), `narrowBenchWeights`/`wideBenchWeights`, `exp_sum_lt_sum_exp` |

Root export module: `Papers/arxiv_2608_24897.lean`.
