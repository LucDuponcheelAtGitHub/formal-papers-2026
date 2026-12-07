# Density of Smooth Inactive Admissible Displacements for Confined Elliptic Membrane Shells

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Paolo Piersanti, *On the feasible set of a membrane shell under confinement. Smooth inactive admissible displacements are dense* (`arXiv:2609.09570v2`, submitted 2026-09-14).

## Source & Attribution

- **Title**: *On the feasible set of a membrane shell under confinement. Smooth inactive admissible displacements are dense*
- **Author(s)**: Paolo Piersanti
- **Copyright**: Copyright © 2026 Paolo Piersanti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09570v2 (`arXiv:2609.09570v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source covered**: `PP_Improved_Density_2026.tex` (with `paper.tex`), covering Section 1 (Geometrical preliminaries), Problem $\mathcal{P}_M(\omega)$, Theorem 1.1 (the Main Theorem), and Parts `(i)`–`(vi)` of its proof.
- All results are proved using standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Formalization Notes

- **Generalization of the confining vector**: The main density theorems (`Papers.arxiv_2609_09570.dense_smoothInactive_in_admissibleSet` and `Papers.arxiv_2609_09570.dense_smoothAdmissible_in_admissibleSet`) hold for any vector $\bm{q} \in \mathbb{E}^3$ satisfying $\bm{\theta}(y)\cdot\bm{q} > 0$ on $\overline{\omega}$, omitting the unused unit-norm assumption $\|\bm{q}\| = 1$.
- **Problem $\mathcal{P}_M(\omega)$**: `Papers.arxiv_2609_09570.IsProblemPMSolution` instantiates the cited linearized change-of-metric tensor $\gamma_{\alpha\beta}(\bm{\eta}) = \frac{1}{2}(\partial_\alpha \eta_\beta + \partial_\beta \eta_\alpha) - \Gamma^\sigma_{\alpha\beta}\eta_\sigma - b_{\alpha\beta}\eta_3$ using the within-closure Christoffel symbols and second fundamental form of $\bm{\theta}$, together with Ciarlet's isotropic membrane shell elasticity tensor.
- **Uniform graph-distance comparison**: In Part `(iii)` (`FlatStripPoincare.lean`), the paper states the two-sided comparison for $L > 0$ and notes $L = 0$ separately; `dist_graphSet_ge_and_le` handles all Lipschitz bounds $L \ge 0$ uniformly via $2\max\{L, 1\}$.
- **Interior localization in Part `(vi)`**: `MollificationDensity.lean` localizes the uniform continuity and Lipschitz estimates directly on nested compact thickenings $K \subseteq K_1 \subseteq K_2 \subseteq \omega$ inside $\omega$, avoiding any ambient Whitney $C^3$ extension while proving the identical density inclusion $\bm{U}_M^{(2)}(\omega) \subseteq \overline{\bm{U}_M^{(3)}(\omega)}$.

## Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`namespace Papers.arxiv_2609_09570`) |
|:--- |:--- |:--- |
| Section 1: surface geometry on $\overline{\omega}$ | `Papers/arxiv_2609_09570/ShellGeometry.lean` | `uniqueDiffOn_closure_of_isBoundedLipschitzDomain`, `covariantTangent`, `IsImmersionOn`, `covariantNormal`, `covariantBasis`, `firstFundFormWithin`, `invFirstFundFormWithin`, `areaElementWithin`, `contravariantBasis`, `inner_contravariantBasis_covariantBasis`, `exists_lipschitz_bound_on_compact_subset`, `secondFundFormWithin`, `christoffelSecondWithin`, `shellElasticityTensor`, `unitDiscTiltMap` |
| Part `(iii)` (graph-distance comparison) & flat strip Poincaré | `Papers/arxiv_2609_09570/FlatStripPoincare.lean` | `graphSet`, `dist_graphSet_ge_and_le`, `dist_graphSet_ge_and_le_of_lipschitzWith`, `euclid2EquivProd`, `curvedStrip`, `rectStrip`, `integral_sq_le_tau_sq_mul_integral_partial_sq_flatStrip` |
| Part `(ii)` (curved-strip Poincaré) & local chart Poincaré | `Papers/arxiv_2609_09570/StripPoincare.lean` | `curvedStripTrace`, `curvedStripTrace_ae_eq_of_continuousOn`, `exists_w1p_extension_across_graph_of_curvedStripTrace_eq_zero`, `curvedStrip_poincare`, `localCurvedStrip_poincare` |
| Part `(iv)` (boundary cover & boundary-layer Poincaré) | `Papers/arxiv_2609_09570/DomainLayerPoincare.lean` | `boundaryStrip`, `infDist_frontier_pos_of_mem`, `eventually_notMem_boundaryStrip`, `exists_boundaryLayer_poincare` |
| Problem $\mathcal{P}_M(\omega)$, hierarchy & Part `(i)` | `Papers/arxiv_2609_09570/ProblemSetup.lean` | `MembraneDispSpace`, `admissibleSet`, `linearizedMetricChange`, `IsProblemPMSolution`, `strictlyPositiveSet`, `compactSupportAdmissibleSet`, `ofTestFunctionTriple`, `smoothAdmissibleSet`, `smoothInactiveSet`, `exists_tendsto_strictlyPositiveSet_of_mem_admissibleSet`, `admissibleSet_subset_closure_strictlyPositiveSet` |
| Part `(v)` (boundary cutoff & $L^2$/$H^1_0$ convergence) | `Papers/arxiv_2609_09570/BoundaryCutoffDensity.lean` | `cutoffRamp`, `layerCutoff`, `lipschitzCutoffMulW1p0`, `cutoffApprox`, `cutoffApprox_mem_compactSupportAdmissibleSet`, `tendsto_setIntegral_boundaryStrip_zero`, `exists_tendsto_compactSupportAdmissibleSet_of_mem_strictlyPositiveSet`, `strictlyPositiveSet_subset_closure_compactSupportAdmissibleSet` |
| Part `(vi)` (mollification estimates & interior density) | `Papers/arxiv_2609_09570/MollificationDensity.lean` | `tendsto_uniform_ball_l2_sq`, `exists_tendsto_smoothInactiveSet_of_mem_compactSupportAdmissibleSet`, `compactSupportAdmissibleSet_subset_closure_smoothInactiveSet` |
| Theorem 1.1 & joint intended-domain witness | `Papers/arxiv_2609_09570/MainTheorem.lean` | `dense_smoothInactive_in_admissibleSet`, `dense_smoothAdmissible_in_admissibleSet`, `exists_tendsto_smoothInactive_of_mem_admissibleSet`, `exists_testFunctionTriple_norm_sub_lt_of_mem_admissibleSet`, `witness_tiltedParabolicCap` |
| Umbrella export | `Papers/arxiv_2609_09570.lean` | Re-exports all eight modules above |

## Intended-Domain Witness

`Papers.arxiv_2609_09570.witness_tiltedParabolicCap` verifies joint non-vacuity of all hypotheses and conclusions on the open unit disc $B(0, 1) \subset \mathbb{R}^2$ parametrized by the tilted parabolic cap $\bm{\theta}(y) = (y_1 + 2, y_2, y_1^2)$ with confining unit vector $\bm{q} = \bm{e}_1$: here $\bm{\theta}\cdot\bm{q} \ge 1$ everywhere on $\overline{\omega}$ while $\bm{a}_3(1/2, 0)\cdot\bm{q} < 0$, illustrating the strict improvement over earlier normal-positivity assumptions, alongside strict coercivity of the elasticity tensor, a nonzero element in $\bm{U}_M^{(3)}(\omega)$, a solution of Problem $\mathcal{P}_M(\omega)$, and both density conclusions.
