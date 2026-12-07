# Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ratan Bahadur Thapa, *"Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion"* (`arXiv:2608.01420`).

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `main.tex` are formalized inside `namespace Papers.arxiv_2608_01420` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion*
- **Author(s)**: Ratan Bahadur Thapa
- **Copyright**: Copyright © 2026 Ratan Bahadur Thapa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01420 (`arXiv:2608.01420v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

1. [`Papers/arxiv_2608_01420/TreeAggregation.lean`](Papers/arxiv_2608_01420/TreeAggregation.lean) — Ordered binary tree aggregation (`TreeN`, `evalTreeN`), aggregation-order diameter (`aod`, `aodQoI`), total variation norm (`tvNorm`, `tvDist`), elementary tree rotations, rotation connectivity (`exists_rotationPath`), and telescope bounds (`prop_assoc_path`, `prop_assoc`, `prop_assoc_real`, `cor_assoc`).
2. [`Papers/arxiv_2608_01420/LocalBalancing.lean`](Papers/arxiv_2608_01420/LocalBalancing.lean) — Positive reference densities (`ProbDensity`), weighted $L^\infty$ chart norm (`pInfNorm`, `PInfBounded`, `PInfLittleO2`), local chart perturbations (`LocalChartPerturbation`), smooth $f$-divergence generators (`SmoothDivergenceGen`, `fDiv`), local coefficients (`coeffA2`, `coeffA3`, `leadingRoot`, `tauCoeff`), Taylor remainder bounds (`taylor_bounds_at_one`), and uniform segment positivity, comparability with $p$, and likelihood-ratio convergence (`lem_chart`).
3. [`Papers/arxiv_2608_01420/BinaryBalancing.lean`](Papers/arxiv_2608_01420/BinaryBalancing.lean) — Quadratic and cubic root-finding approximations (`quadBalancePhi2`, `cubicBalancePhi3`) and pointwise contrast bounds for $f$-divergence residuals.
4. [`Papers/arxiv_2608_01420/BinaryAsymptotics.lean`](Papers/arxiv_2608_01420/BinaryAsymptotics.lean) — Second- and third-order $\varepsilon$-expansions of left and right $f$-divergences (`fDiv_left_asymptotic`, `fDiv_right_asymptotic`) and of the binary balancing residual (`balancingResidual_asymptotic`).
5. [`Papers/arxiv_2608_01420/BinaryDerivative.lean`](Papers/arxiv_2608_01420/BinaryDerivative.lean) — Parametric differentiation of $f$-divergences (`hasDerivAt_fDiv_left`, `hasDerivAt_balancingResidual`) and second-order expansion of $\partial_t \Phi_\varepsilon(t)$ (`deriv_balancingResidual_asymptotic`).
6. [`Papers/arxiv_2608_01420/BinaryRootTheorem.lean`](Papers/arxiv_2608_01420/BinaryRootTheorem.lean) — Existence, local uniqueness, and convergence of the balancing weight (`lem_root`), and the two-factor local expansion theorem (`thm_binary`).
7. [`Papers/arxiv_2608_01420/TreeExpansion.lean`](Papers/arxiv_2608_01420/TreeExpansion.lean) — Recursive tree aggregation protocol (`IsAdmissibleTree`, `localBalancingWeight`, `protocolOutput`, `protocolSubtreeDensity_integral_one`), subtree second-order coefficients (`subtreeSecondCoeff`), $n$-ary local expansion (`thm_tree`), third-derivative vanishing specialization (`cor_thm_tree_thirdDeriv_zero`), local-chart $L^1$ bounds (`tvNorm_add_pInfBounded`, `tvNorm_le_pInfNorm`), and elementary rotation curvature (`rotationCurvature`, `prop_rotation_diff`, `prop_rotation_dist`, `prop_rotation_dist_of_seminorm`).
8. [`Papers/arxiv_2608_01420/PosteriorContrasts.lean`](Papers/arxiv_2608_01420/PosteriorContrasts.lean) — Explicit three-state witness family (`threeStateFamily`, `thm_witness`), Kullback–Leibler specialization (`smoothDivergenceGen_klFun`, `kl_threeState_contrast`), and bounded functional pairing (`prop_qoi`, `prop_qoi_unitBall`).
9. [`Papers/arxiv_2608_01420/NormalExample.lean`](Papers/arxiv_2608_01420/NormalExample.lean) — Standard normal density example on $\mathbb{R}$ (`stdNormalDensity`, `probDensity_stdNormalDensity`, `scorePerturb_stdNormal_pInfBounded`, `ex_normal`) and non-vacuous piecewise perturbation witnesses (`ex_normal_nonvacuous`, `ex_normal_tvDist_rotation`).
10. [`Papers/arxiv_2608_01420/CorrectedCharts.lean`](Papers/arxiv_2608_01420/CorrectedCharts.lean) — Carried second-order chart states (`CarriedCoeffState`), associative corrected merge (`correctedMerge`, `correctedMerge_assoc`), exact second-order normal form (`thm_normalform`), affine normal form comparison and `TreeExpansion` bridge (`affineNormalFormMerge`, `betaF`, `rotationCoboundary`, `rotationCoboundary_betaF_eq_rotationCurvature`), small-`ε` chart regularity (`correctedChartDensity_probDensity`), operator correction observation (`HasLocalMergeRemainder`, `evalRealizedTree_sub_chart_le`, `rem_corrected_operator`, `evalRealizedTree_sub_chart_le_of_chart`, `rem_corrected_operator_of_chart`), and three-state witness instantiation (`threeState_corrected_vs_coboundary`).
11. [`Papers/arxiv_2608_01420/DiameterAsymptotics.lean`](Papers/arxiv_2608_01420/DiameterAsymptotics.lean) — Protocol-specific aggregation-order diameters (`rootSecondCoeff`, `protocolAod`, `protocolAodQoI`, `secondOrderCoeffDiam`, `secondOrderQoIDiam`, `qoiSeminorm`), local-chart QoI seminorm lemmas (`qoiSeminorm_smul`, `qoiSeminorm_add_pInfBounded`, `qoiSeminorm_le_pInfNorm`), finiteness of `TreeN n` (`finite_treeN`), and $\varepsilon^2$ asymptotic diameter expansions (`prop_diameter_asymptotic_density`, `prop_diameter_asymptotic_qoi`, `prop_diameter_asymptotic`, `prop_diameter_asymptotic_tvDist`).
12. [`Papers/arxiv_2608_01420/StabilityBounds.lean`](Papers/arxiv_2608_01420/StabilityBounds.lean) — Context propagation and ancestor mass attenuation (`secondOrderContextOp`, `rotationContextModulus`), pathwise and global rotation stability bounds (`thm_rotation_bound`, `cor_global_bound`), and obstruction lower bounds (`thm_lower`, `thm_lower_real`, `thm_lower_root`).
13. [`Papers/arxiv_2608_01420/ScalarCalibration.lean`](Papers/arxiv_2608_01420/ScalarCalibration.lean) — Positive scaling equivariance and invariance (`leadingRoot_scale`, `tauCoeff_scale`, `subtreeMass_scale`, `subtreeFirstCoeff_scale`, `subtreeSecondCoeff_scale`, `isAdmissibleTree_scale`) and persistence of the nonzero three-state second-order obstruction under any scalar weight calibration (`prop_scalar`, `prop_scalar_protocol`).

## Source Correspondence

| Source label | Location | Lean declaration(s) |
|:--- |:--- |:--- |
| `\label{def:puq}` | `main.tex` §3 | `aod`, `aodQoI`, `tvNorm`, `tvDist` |
| `\label{prop:assoc}` | `main.tex` §3 | `prop_assoc_path`, `prop_assoc`, `prop_assoc_real` |
| `\label{cor:assoc}` | `main.tex` §3 | `cor_assoc` |
| `\label{lem:chart}` | `main.tex` §4 | `lem_chart` |
| `\label{lem:root}` | `main.tex` §4 | `lem_root` |
| `\label{thm:binary}` | `main.tex` §4 | `thm_binary` |
| `\label{thm:tree}` | `main.tex` §5 | `thm_tree`, `cor_thm_tree_thirdDeriv_zero` |
| `\label{prop:rotation}` | `main.tex` §5 | `rotationCurvature`, `prop_rotation_diff`, `prop_rotation_dist`, `prop_rotation_dist_of_seminorm` |
| `\label{thm:witness}` | `main.tex` §6 | `thm_witness`, `kl_threeState_diff`, `kl_threeState_contrast` |
| `\label{prop:qoi}` | `main.tex` §6 | `prop_qoi`, `prop_qoi_unitBall` |
| `\label{ex:normal}` | `main.tex` §6 | `stdNormalDensity`, `ex_normal`, `ex_normal_nonvacuous`, `ex_normal_tvDist_rotation` |
| `\label{thm:normalform}` | `main.tex` §7 | `correctedMerge_assoc`, `thm_normalform`, `correctedChartDensity_probDensity` |
| Remark 13 | `main.tex` §7 | `affineNormalForm_sub_eq_rotationCoboundary`, `rotationCoboundary_betaF_eq_rotationCurvature`, `HasLocalMergeRemainder`, `evalRealizedTree_sub_chart_le`, `rem_corrected_operator`, `rem_corrected_operator_of_chart` |
| `\label{prop:diameter-asymptotic}` | `main.tex` §8 | `prop_diameter_asymptotic_density`, `prop_diameter_asymptotic_qoi`, `prop_diameter_asymptotic`, `prop_diameter_asymptotic_tvDist` |
| `\label{thm:rotation-bound}` | `main.tex` §8 | `thm_rotation_bound_path`, `thm_rotation_bound` |
| `\label{cor:global-bound}` | `main.tex` §8 | `cor_global_bound_coeffDiam`, `cor_global_bound` |
| `\label{thm:lower}` | `main.tex` §8 | `thm_lower`, `thm_lower_real`, `thm_lower_root` |
| `\label{prop:scalar}` | `main.tex` §8 | `leadingRoot_scale`, `tauCoeff_scale`, `subtreeSecondCoeff_scale`, `prop_scalar`, `prop_scalar_protocol` |
