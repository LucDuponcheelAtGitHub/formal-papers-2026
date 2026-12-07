# Universality of Neural Network Field Theory (`arXiv:2601.14453v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Christian Ferko, James Halverson, and Aaron Mutchler**, *"Universality of Neural Network Field Theory"* (`arXiv:2601.14453v1`, `letter.tex`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Universality of Neural Network Field Theory*
- **Author(s)**: Christian Ferko, James Halverson, Aaron Mutchler
- **Copyright**: Copyright © 2026 Christian Ferko, James Halverson, Aaron Mutchler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.14453 (`arXiv:2601.14453v1`); arXiv hep-th (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, propositions, theorems, and analytic derivations in `arXiv:2601.14453v1` inside `namespace Papers.arxiv_2601_14453`:

1. **Path-space stochastic processes and neural network duality (Sections 1–3)**:
   - Lattice kinetic scaling $a^d((\phi(x + an) - \phi(x))/a)^2$ and the critical increment exponent $\alpha = 1 - d/2$ ($d = 1 \implies \alpha = 1/2$, $d = 2 \implies \alpha = 0$, $d \ge 3 \implies \alpha < 0$).
   - Path spaces $(E^T, \mathcal{E}^{\otimes T})$, evaluation maps $\pi_t$, finite marginal laws, output-space and parameter-space correlation functions, single-hidden-layer sigmoid architectures, trivial representations (with uncountable parameter space on $T = \mathbb{R}$ and $T = [a, b]$), and the commuting factorization triangle in `MeasCat`.
2. **Universality for Generalized Quantum Systems and Tempered Distributions (Section 3)**:
   - Exact and almost-sure generalized quantum systems (GQS), Polish and Lusin spaces as GQS targets, and Borel-invertible neural network representations with countable parameters $\mathbb{R}^{\mathbb{N}}$ and single parameters $[0, 1]$, preserving all finite marginal laws and correlation functions.
   - Main universality theorem for Euclidean QFTs: $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$ (and its closed Hermitian/real subspace) is an uncountable Lusin standard Borel space (while failing first countability and pseudometrizability for $d \ge 1$), admitting countable-parameter and single-parameter Borel-invertible NN representations, together with the explicit polynomial-growth Hermite coefficient expansion and reconstruction.
   - Additional GQS instances ($L^2([a, b])$, $C([a, b], \mathbb{R})$, $C(\mathbb{R}^d, \mathbb{R})$), single uniform $U([0, 1])$ sampling representations, and the Cantor-diagonalization splitting map pushing the uniform law on $[0, 1]$ forward to the countably infinite i.i.d. uniform product law on $[0, 1]^{\mathbb{N}}$.
3. **2d Liouville CFT on $S^2$ and the DOZZ Formula (Section 4, Appendices A–B)**:
   - Unit two-sphere geometry $S^2 \subset \mathbb{R}^3$, real orthonormal spherical harmonics $Y_{\ell, m}$ with zero curvature integrals for $\ell \ge 1$, zero-mode curvature coupling $2 Q c$, and diagonal addition formula $\sum_m Y_{\ell, m}(x)^2 = (2\ell + 1)/(4\pi)$.
   - Normal-ordered exponentials of centered Gaussian variables, smeared fields $X_\epsilon(x)$, truncated free-field architecture $\phi_\theta = c + X_a$ with independent Gaussian mode coefficients $a_{\ell, m} \sim \mathcal{N}(0, 4\pi/(\ell(\ell+1)))$, finite-width Gaussianity, pointwise variance divergence as $L \to \infty$, Girsanov shift identity, continuous and pixelated Gaussian multiplicative chaos (GMC) mass $M_X$, importance sampling identity, zero-mode change of variables $t = e^{2bc}$, conditional exponential parameter-space three-point integral, and closed-form Gamma evaluation $M_X^{-s}\Gamma(s)$.
   - Liouville parameters $Q = b + b^{-1}$, $\Delta_\alpha = \alpha(Q - \alpha)$, $c_L = 1 + 6Q^2$, $s = (\sum_i \alpha_i - Q)/b$, Zamolodchikov's $\Upsilon_b$ function and its integral representation on $0 < \mathrm{Re}(z) < Q$, the DOZZ structure constant $C(\alpha_1, \alpha_2, \alpha_3)$ and spherical three-point function, permutation symmetry, strict positivity inside the Seiberg and convergence bounds, $b \leftrightarrow b^{-1}$ duality, and genuine vanishing at the Seiberg boundary $\alpha_i = Q/2$ with positive prefactor and positive denominator.

Figures 1–3 of `letter.tex` (`plots/dozz_prl_plot_pointwise_IS_final.pdf`, `plots/schwartz_dist_field_config.pdf`, `plots/fig_dozz_theory_vs_exp.pdf`) display Monte Carlo numerical simulations comparing finite-$L$ pixelated NN-FT sampling against the exact DOZZ formula and visualizing spike growth at large $L$; all underlying analytical formulas, distributions, variance divergence, pixel-discretized GMC mass, importance sampling, and DOZZ boundary behavior are formalized, while the empirical simulation plots themselves are not mathematical theorem statements.

## Module Inventory

### Paper Modules (`Papers/arxiv_2601_14453/`)

| Module | Summary |
| --- | --- |
| `Papers.arxiv_2601_14453` | Root export module re-exporting all six submodules below. |
| `Papers.arxiv_2601_14453.Defs` | Evaluation maps, stochastic processes, joint marginal laws, output/parameter correlators, sigmoid & single-hidden-layer nets, `NNRepresentation`, `HasCountableParamNNRep`, `HasUnitIntervalNNRep`, `HasUniformUnitNNRep`, `IsExactGQS`, `IsAlmostSureGQS`, and non-vacuity witnesses. |
| `Papers.arxiv_2601_14453.GQSUniversality` | Lattice kinetic scaling (`latticeKineticTerm_*`), NN/stochastic-process duality, trivial uncountable representations, `MeasCat` commuting triangle (`hasNNRepresentation_iff_measCat_factorizes`), and general exact/almost-sure GQS universality (`hasCountableParamNNRep_of_isExactGQS`, `hasUnitIntervalNNRep_of_isExactGQS`, `hasAENNRepresentation_*`). |
| `Papers.arxiv_2601_14453.Universality` | Tempered distribution and Hermitian tempered distribution universality (`isExactGQS_temperedDistribution`, `hasBijectiveMeasurableNNRep_piReal_temperedDistribution`, `hasUnitIntervalNNRep_temperedDistribution`, `not_pseudoMetrizableSpace_temperedDistribution`, Hermite expansion/reconstruction), $L^2([a,b])$ / continuous-function GQS instances, uniform $[0, 1]$ representation (`hasUniformUnitNNRep_of_isExactGQS`, `paramCorrelator_uniformUnitNNRep_eq`), and Cantor diagonalization (`map_cantorDiagonalSplit`). |
| `Papers.arxiv_2601_14453.SphereHarmonics` | `Sphere2`, `sphereAreaMeasure`, `normalOrderExp` and Wick identity, `smearedField`, orthonormal real spherical harmonics `sphereHarmonic`, curvature integrals (`integral_sphereHarmonic_ricci_eq_zero`, `zeroMode_curvature_integral`), and diagonal addition formula (`sum_sq_sphereHarmonic`). |
| `Papers.arxiv_2601_14453.LiouvilleFields` | `freeFieldMeasure`, `truncatedFreeField`, `liouvilleField`, `pairedFreeField`, finite-width Gaussianity (`hasLaw_pairedFreeField`, `hasLaw_truncatedFreeField_eval`), variance divergence (`tendsto_pointwiseVar_atTop`), Girsanov shift (`integral_mul_prod_normalOrderExp_eq_shift`), `gmcMass`, `discreteGmcMass`, `importance_sampling_expectation`, zero-mode change of variables, `dozz_parameter_space_integral`, and `nonVacuity_liouvilleField_parameterSpace`. |
| `Papers.arxiv_2601_14453.LiouvilleDOZZ` | `backgroundCharge`, `conformalWeight`, `centralCharge`, `deltaCombination`, `exponentS`, `gammaRatio`, `dozzPrefactor`, `dozzUpsilonFactor`, `dozzStructureConstant`, `liouvilleThreePoint`, `log_upsilonB_eq_integral`, symmetry, positivity (`dozzStructureConstant_pos_of_lt_one`, `liouvilleThreePoint_pos_of_lt_one`), $b \leftrightarrow b^{-1}$ duality (`dozzStructureConstant_duality`), genuine Seiberg boundary vanishing (`dozzUpsilonFactor_eq_zero_of_eq_half_*`, `dozzStructureConstant_eq_zero_of_eq_half_*`, `*_eq_zero_of_seiberg_*`), and non-vacuity witnesses (`nonVacuity_seibergBoundary_half`, `nonVacuity_seibergBoundary_all_half`). |

### Shared Reusable `PaperLib` Modules Added

- `PaperLib.Analysis.Distribution.SchwartzSpace.TemperedBorel`: separability and Polish structure of Euclidean Schwartz space $\mathcal{S}(\mathbb{R}^d, \mathbb{C})$, Hermite sequence characterization of tempered distributions, Lusin / standard Borel / uncountability structure of $\mathcal{S}'(\mathbb{R}^d, \mathbb{C})$, Borel isomorphisms to $\mathbb{R}^{\mathbb{N}}$ and $[0, 1]$, and failure of first countability and pseudometrizability for $d \ge 1$.
- `PaperLib.Analysis.SpecialFunctions.DoubleGamma.Upsilon`: complex and real Zamolodchikov $\Upsilon_b$ function, strip integral representation and analyticity on $0 < \mathrm{Re}(z) < Q$, reflection/duality/shift functional equations, lattice zeros, and explicit evaluation of $\Upsilon_b'(0)$.
