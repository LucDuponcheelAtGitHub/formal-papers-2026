# Selecting Interpretable Circular Coordinates from Data (`arXiv:2607.08230v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vincent P. Grande and Marina Meilă, *Selecting Interpretable Circular Coordinates from Data* (`arXiv:2607.08230v1`, `math.AT`).

## Formalization Notes

None.

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and algorithmic optimality statements in `arXiv:2607.08230v1` hold as stated under the paper's standing regularity and positivity assumptions.

## Source & Attribution

- **Title**: *Selecting Interpretable Circular Coordinates from Data*
- **Author(s)**: Vincent P. Grande, Marina Meila
- **Copyright**: Copyright © 2026 Vincent P. Grande, Marina Meila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08230 (`arXiv:2607.08230`, formalized from `arXiv:2607.08230v1`; arXiv math.AT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations reside inside `namespace Papers.arxiv_2607_08230` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **In formal scope**: Every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, and algorithmic optimality guarantee in Sections 2–3 (`SelectingCircularCoordinates.tex`, `circular-discrete.tex`, `circular-algorithm.tex`, `circular-diffusion-comparison.tex`) and Appendices A–B (`appendix.tex`, `circular-convergence.tex`), together with concrete non-vacuity witnesses on the Riemannian circle and explicit matrix instances.
- **Outside formal proof scope**: Empirical evaluations, datasets, and figures in Section 4 (`circular-expe.tex`: synthetic circle/torus validation, ethanol quantum molecular dynamics simulations, and head-direction neural recordings) and informal discussion prose (`circular-intro.tex`, `circular-discussion.tex`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2607_08230.lean`](Papers/arxiv_2607_08230/) | Root re-export of all submodules |
| [`SphereAverage.lean`](Papers/arxiv_2607_08230/SphereAverage.lean) | Canonical sphere surface measures, Lemma A.1, kernel moments `m₀, m₂`, Vietoris–Rips constants, radial ball integrals |
| [`ContinuousHodge.lean`](Papers/arxiv_2607_08230/ContinuousHodge.lean) | Continuous circular coordinates, angular pullback forms, Hodge decomposition, vector matroid reduction, Theorem 3.2, `Circle` witness |
| [`DiscreteAndAlgorithm.lean`](Papers/arxiv_2607_08230/DiscreteAndAlgorithm.lean) | Short angular lift, triangle defects, discrete harmonic representatives, matroid optimization, CIRCOL Algorithm 1, `L₀`/`L₁` comparison |
| [`NormalCoords.lean`](Papers/arxiv_2607_08230/NormalCoords.lean) | Short-range geodesic integrals, skew-symmetry, measurability, local orthonormal-frame normal coordinates and Jacobian change of variables |
| [`NormalTaylor.lean`](Papers/arxiv_2607_08230/NormalTaylor.lean) | Uniform normal-coordinate Taylor expansions of geodesic integrals, Riemannian volume Jacobians, and `C²` densities |
| [`ContinuumConvergence.lean`](Papers/arxiv_2607_08230/ContinuumConvergence.lean) | Lemma A.2, Corollary A.3, Lemma A.4, Corollary A.5, Proposition A.6, and Appendix B exponent `a = 1` uniqueness |
| [`StochasticBigO.lean`](Papers/arxiv_2607_08230/StochasticBigO.lean) | `IsBigOInProbAtTop` API, oriented `1`-skeletons, empirical kernel masses, discrete cochain inner product |
| [`ConditionalBernstein.lean`](Papers/arxiv_2607_08230/ConditionalBernstein.lean) | Conditional Bernstein tail inequalities and empirical reciprocal replacement (`Step 1` of Proposition A.7) |
| [`SamplingError.lean`](Papers/arxiv_2607_08230/SamplingError.lean) | Order-2 U-statistic Hoeffding decomposition and general sampling error bound (`Step 2` of Proposition A.7) |
| [`Consistency.lean`](Papers/arxiv_2607_08230/Consistency.lean) | Proposition A.7, Theorem A.8 / Theorem 3.1, Corollary A.9, and joint Riemannian circle witness |

## Source Correspondence

| Source Item | Location (`arXiv:2607.08230v1`) | Lean Declaration(s) in `Papers.arxiv_2607_08230` |
|:--- |:--- |:--- |
| Continuous circular coordinates, $g^* d\theta$, Dirichlet energy | `SelectingCircularCoordinates.tex:154–210` | `pulledBackAngularForm`, `HasIntegerPeriods`, `circularCoordOfForm`, `dirichletEnergy` |
| Continuous Gram/projection, Hodge energy splitting, matroid reduction | `SelectingCircularCoordinates.tex:211–239` | `gramMatrix`, `harmonicProj`, `harmonicRep`, `formL2NormSq_eq_harmonic_add_exact`, `isBase_vectorMatroid_iff_basis_deRham`, `dirichletEnergy_min_basis_eq_greedy` |
| Kernel constants $m_0, m_2$, Vietoris–Rips weights, cochain inner product | `circular-discrete.tex:35–80` | `kernelMomentZero`, `kernelMomentTwo`, `vrKernel_normalization_const`, `bandwidthKernel`, `empiricalKernelMass`, `discreteCochainInner`, `manifoldCochainInner` |
| Theorem (Consistency of the cochain inner product) | `circular-discrete.tex:83–97` | `discrete_inner_product_consistency`, `discrete_inner_product_tendstoInMeasure` |
| Discrete harmonic representatives, short angular difference, $P = Q^{-1} A^\top M G$ | `circular-discrete.tex:103–156` | `shortAngularLift`, `shortAngularDiff`, `triangleDefect`, `existsUnique_discreteHarmonic_min`, `discreteGram`, `discreteProjMatrix`, `cochainNormSq_eq_proj_add_residual`, `discreteProj_and_cost_scale_invariant` |
| Theorem (Noisy homology class orthogonality) | `circular-discrete.tex:165–213` | `associatedHarmonicForm`, `existsUnique_associatedHarmonicForm`, `noisy_homology_class_orthogonal`, `exists_circle_nonvacuity_witness` |
| Definition (Matroid) | `circular-algorithm.tex:2–8` | `IsFiniteMatroidFamily`, `isFiniteMatroidFamily_iff_exists_matroid` |
| Theorem (Matroid optimisation, Edmonds 1971) | `circular-algorithm.tex:10–13` | `edmonds_matroid_optimisation`, `edmonds_finiteMatroidFamily_optimisation` |
| Algorithm 1 (\textsc{circol}) optimality | `circular-algorithm.tex:14–54` | `projectionMatroid`, `circolChain`, `circolGreedy`, `circolGreedy_isBasis_and_min_cost`, `circol_nonvacuity_example` |
| Diffusion vs. circular coordinates ($L_0 \to L_1$, path integrals) | `circular-diffusion-comparison.tex:1–50` | `coboundary0`, `coboundary1`, `graphLaplacian`, `hodgeLaplacian1`, `hodgeLaplacian1_exact_eigenvector`, `hodgeLaplacian1_harmonic_mem_ker`, `pathIntegral_edgeDiff_eq_sub`, `cycleIntegral_edgeDiff_eq_zero` |
| Short-range geodesic integral $\alpha(x, y)$ & skew-symmetry | `circular-convergence.tex:10–25` | `injBall`, `geodesicIntegral`, `geodesicIntegral_unitSpeed`, `geodesicIntegral_symm` |
| Lemma (Sphere-average identity) | `circular-convergence.tex:30–53` | `sphereAverage_continuousLinearMap`, `sphereAverage_alternatingFormInner`, `sphereAverage_tangentSpace` |
| Lemma (Short-range kernel localization) | `circular-convergence.tex:70–169` | `shortRange_kernel_localization`, `exists_uniform_geodesicIntegral_taylor`, `exists_uniform_normalJacobian_bound` |
| Corollary (Continuum pairwise formula under uniform sampling) | `circular-convergence.tex:174–194` | `continuum_pairwise_uniform_expansion`, `continuum_pairwise_formula_uniform` |
| Lemma (Kernel-mass expansion) & density ratio | `circular-convergence.tex:204–247` | `densityMeasure`, `kernelDensity`, `kernel_mass_expansion`, `exists_bounds_kernelDensity`, `density_ratio_expansion` |
| Corollary (Density-corrected continuum pairwise formula) | `circular-convergence.tex:250–291` | `continuumInnerFunctional`, `density_corrected_continuum_pairwise_formula` |
| Proposition (Deterministic bias) | `circular-convergence.tex:360–377` | `deterministic_bias_bound`, `deterministic_bias`, `deterministic_bias_along` |
| Proposition (Sampling error) | `circular-convergence.tex:385–663` | `isBigOInProbAtTop_reciprocalDiff`, `isBigOInProbAtTop_discreteInner_sub_tilde`, `isBigOInProbAtTop_samplingError_general`, `sampling_error_manifold` |
| Theorem (Consistency of the discrete inner product) | `circular-convergence.tex:665–707` | `discrete_inner_product_consistency`, `discrete_inner_product_tendstoInMeasure` |
| Corollary (Balanced bandwidth) & joint witness | `circular-convergence.tex:715–745` | `balanced_bandwidth_rate`, `exists_consistency_joint_witness` |
| Appendix B (Exponent $a \in \mathbb{R}$ and uniqueness of $a = 1$) | `appendix.tex:3–32` | `generalizedExponentFunctional`, `generalizedExponentFunctional_asymptotic`, `generalizedExponent_unique_one` |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2607_08230'
```
