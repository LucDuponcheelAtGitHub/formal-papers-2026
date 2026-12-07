# Formalization of `arXiv:2604.21174v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Making Gaussian Kolmogorov-Arnold Networks Reliable and Accurate*
- **Author(s)**: Amir Noorizadegan, Sifan Wang, Leevan Ling
- **Copyright**: Copyright © 2026 Amir Noorizadegan, Sifan Wang, Leevan Ling (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21174 (`arXiv:2604.21174v3`);
  DOI: https://doi.org/10.1016/j.neucom.2026.134771; Neurocomputing, 703, 134771, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from
  the source preprint. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Overview & Scope

This formalization covers every mathematical theorem, proposition, analytical derivation, and
exact PDE/boundary benchmark claim in `GKAN_20260711_clean.tex`
(`arXiv:2604.21174v3`). All proofs are machine-checked in Lean 4 under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems. All
declarations live inside `namespace Papers.arxiv_2604_21174` and are re-exported from
`Papers/arxiv-2604.21174.lean`.

Experimental training sweeps, Halton-point regression plots, empirical power-law curve fitting
(`R²` values), and empirical RMSE comparisons across Figures 1–18, Sections 3.3–3.4, 4.2–4.8,
and Appendix A are computational/empirical studies rather than deductive mathematical theorems and
are not formalized as Lean proofs; the mathematical definitions and analytical identities
underlying those sections (uniform centers, variable-scale feature maps, diagnostic thresholds,
Helmholtz and Black-Scholes exact PDE solutions, and the Matérn-5 overlap lower scale) are
formalized in full.

## Module Map

| Module | Paper Sections | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv-2604.21174/Defs.lean` | §2.1 (Theorem 1), §2.2, §3.1, §4.7 | `kolmogorov_superposition_theorem`, `uniformCenters`, `gaussianFeature`, `variableGaussianFeature`, `gaussianEdge`, `stackedFeature`, `blockCoeffMatrix`, `kanLayerEval`, `layerOp`, `kanLayerEval_gaussianEdge_eq_layerOp`, `DeepGaussianKAN`, `DeepGaussianKAN.eval`, `DeepGaussianKAN.eval_eq_downstream_comp_firstLayer`, `scalarKernel`, `firstLayerKernel`, `firstLayerKernel_eq_sum_scalarKernel`, `coordFeatureMatrix`, `firstLayerFeatureMatrix`, `empiricalKernelMatrix`, `empiricalKernelMatrix_eq_sum`, `empiricalKernelMatrix_posSemidef` |
| `Papers/arxiv-2604.21174/Bottleneck.lean` | §3.2 (Proposition 2), App. B, §4.7 | `first_layer_bottleneck_part_i`, `first_layer_bottleneck_part_ii`, `tendsto_gaussianFeature_atTop`, `tendsto_stackedFeature_atTop`, `tendsto_firstLayerFeatureMatrix_atTop`, `tendsto_empiricalKernelMatrix_atTop`, `rank_empiricalKernelMatrix_limit`, `tendsto_firstHidden_atTop`, `proposition_first_layer_bottleneck`, `tendsto_variableGaussianFeature_atTop` |
| `Papers/arxiv-2604.21174/Conditioning.lean` | §4.1 (Proposition 3), App. C | `leastSquaresObj`, `isMinOn_leastSquaresObj_iff_normalEq`, `sq_singularValue_eq_eigenvalues₀_gram`, `fullColumnRank_iff_isUnit_gram`, `fullColumnRank_iff_posDef_gram`, `rankDeficient_iff_not_isUnit_gram`, `spectralCond`, `gramCond`, `l2CondNumber_gram_eq_sq_div_singularValue`, `proposition_gram_vs_feature_conditioning`, `proposition_gram_vs_feature_conditioning_firstLayer`, `fullColumnRank_of_numericalFullRank`, `gramCond_lt_of_spectralCond_lt_float32` |
| `Papers/arxiv-2604.21174/MaternAndBenchmarks.lean` | §4.9, §4.10, §4.11, App. D | `gaussianProfile_eq_exp_neg_one_iff`, `maternPoly`, `maternFeature`, `matern5Profile`, `hasDerivAt_matern5Aux`, `strictAntiOn_matern5Aux`, `existsUnique_matern5OverlapRoot`, `matern5OverlapRoot_bounds`, `existsUnique_matern5LowerScale`, `matern5LowerScale_coeff_bounds`, `matern5LowerScale_uniform_bounds`, `helmholtzExact_boundary_zero`, `helmholtzExact_pde`, `digitalCallExact_d2_eq`, `digitalCallExact_pde`, `tendsto_digitalCallExact_spot_zero`, `tendsto_digitalCallExact_terminal_gt`, `tendsto_digitalCallExact_terminal_lt` |
| `Papers/arxiv-2604.21174.lean` | All | Umbrella re-export of all four modules |

## Statement-by-Statement Correspondence

- **Theorem 1 (`thm:kst`, `GKAN_20260711_clean.tex:179–193`)**: `kolmogorov_superposition_theorem`
  (derived from `ContinuousMap.exists_universal_inner_kolmogorovSuperposition`).
- **Gaussian KAN layer matrix equivalence (`eq:kan_layer_definition`–`eq:layer_operator_definition`,
  `GKAN_20260711_clean.tex:212–321`)**: `kanLayerEval_gaussianEdge_eq_layerOp`,
  `DeepGaussianKAN.eval_eq_downstream_comp_firstLayer`.
- **Additive first-layer kernel & empirical kernel block sum (`eq:first_layer_kernel_sum`,
  `eq:empirical_first_layer_kernel_sum`, `GKAN_20260711_clean.tex:357–428`)**:
  `firstLayerKernel_eq_sum_scalarKernel`, `empiricalKernelMatrix_apply`,
  `empiricalKernelMatrix_eq_sum`, `empiricalKernelMatrix_posSemidef`.
- **Proposition 2 (`prop:first_layer_bottleneck`, `GKAN_20260711_clean.tex:450–517`, Appendix B
  `2088–2200`)**: `proposition_first_layer_bottleneck`, together with
  `first_layer_bottleneck_part_i`, `first_layer_bottleneck_part_ii`,
  `tendsto_stackedFeature_atTop`, `tendsto_firstLayerFeatureMatrix_atTop`,
  `tendsto_empiricalKernelMatrix_atTop`, `rank_empiricalKernelMatrix_limit`, and
  `tendsto_firstHidden_atTop`.
- **Least-squares normal equations (`eq:least_squares_objective`, `eq:normal_equations`,
  `GKAN_20260711_clean.tex:718–731`)**: `isMinOn_leastSquaresObj_iff_normalEq`.
- **Proposition 3 (`prop:gram_vs_feature_conditioning`, `GKAN_20260711_clean.tex:761–783`, Appendix C
  `2204–2261`)**: `proposition_gram_vs_feature_conditioning`,
  `proposition_gram_vs_feature_conditioning_firstLayer`, `sq_singularValue_eq_eigenvalues₀_gram`,
  `l2CondNumber_gram_eq_sq_div_singularValue`, `fullColumnRank_of_numericalFullRank`, and
  `gramCond_lt_of_spectralCond_lt_float32`.
- **Helmholtz exact benchmark (`eq:helmholtz_pde`–`eq:helmholtz_forcing`,
  `GKAN_20260711_clean.tex:1309–1337`)**: `helmholtzExact_boundary_zero`, `helmholtzExact_pde`.
- **Black–Scholes digital call option exact benchmark (`eq:bs_pde`–`eq:bs_d2`,
  `GKAN_20260711_clean.tex:1420–1462`)**: `digitalCallExact_d2_eq`, `digitalCallExact_pde`,
  `tendsto_digitalCallExact_spot_zero`, `tendsto_digitalCallExact_terminal_gt`,
  `tendsto_digitalCallExact_terminal_lt`.
- **Matérn-5 lower scale derivation (`subsec:matern_scale_interval`, Appendix D,
  `GKAN_20260711_clean.tex:1480–1592, 2263–2323`)**: `gaussianProfile_eq_exp_neg_one_iff`,
  `existsUnique_matern5OverlapRoot`, `matern5OverlapRoot_bounds` (`2.90462 < s* < 2.90464`),
  `existsUnique_matern5LowerScale`, `matern5LowerScale_coeff_bounds`
  (`1.08865 < √10 / s* < 1.08875`), and `matern5LowerScale_uniform_bounds`.
