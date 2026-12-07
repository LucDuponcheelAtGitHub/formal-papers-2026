# Watch Your Neighbors: Training Statistically Accurate Chaotic Systems with Local Phase Space Information

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two formal discrepancies identified in Joon-Hyuk Ko, Andrus Giraldo, and Deok-Sun Lee, *"Watch your neighbors: Training statistically accurate chaotic systems with local phase space information"*, `arXiv:2605.14405v1` (`neurips_2026.tex`), together with machine-checked Lean 4 counterexamples and amended statements in [`Papers/arxiv_2605_14405/NeighborhoodDynamics.lean`](Papers/arxiv_2605_14405/NeighborhoodDynamics.lean).

---

### 1. Vanishing Discrepancy on Evolved Covers Does Not Imply Equal Evolved Cover Sets

- **Source location**: `arXiv:2605.14405v1`, Section 4 (`neurips_2026.tex`, lines 269–276) and Appendix D.2 (lines 589–590).
- **Statement in source**: Comparing the evolved covers $\{\phi_{\Delta t}(U_i)\}_{i=1}^P$ and $\{\phi_{\Delta t;\theta}(U_i)\}_{i=1}^P$ via the pairwise discrepancy
  $$\ell\!\left(\left.(\phi_{\Delta t;\theta})_\#\mu\right|_{\phi_{\Delta t;\theta}(U_i)},\, \left.(\phi_{\Delta t})_\#\mu\right|_{\phi_{\Delta t}(U_i)}\right),$$
  lines 269–276 state:
  $$\ell = 0 \quad \Longrightarrow \quad \phi_{\Delta t}(U_i) = \phi_{\Delta t;\theta}(U_i), \qquad i = 1, \dots, P,$$
  and lines 276–277 conclude that when the loss vanishes, the two evolved covers coincide so the restricted pushforward measures are compared on the same sets.
- **Note**: By Appendix D.2 (lines 589–590), $\ell(\nu_1, \nu_2) = \mathrm{MMD}^2(\kappa, \nu_1, \nu_2)$ with characteristic kernel $\kappa$ vanishes if and only if $\nu_1 = \nu_2$ as measures. Equality of the restricted pushforward measures $\left.((\phi_{\Delta t;\theta})_\#\mu)\right|_{\phi_{\Delta t;\theta}(U_i)} = \left.((\phi_{\Delta t})_\#\mu)\right|_{\phi_{\Delta t}(U_i)}$ constrains only the $\mu$-measure of Borel subsets inside the support $\mathcal{A}$ of $\mu$ and does not force the open neighborhood images $\phi_{\Delta t;\theta}(U_i)$ and $\phi_{\Delta t}(U_i)$ to agree off $\mathcal{A}$. Two $C^\infty$ diffeomorphisms that agree on $\mathcal{A}$ while differing at points of $U_i \setminus \mathcal{A}$ yield $\mathrm{MMD}^2 = 0$ on every evolved cover pair while $\phi_{\Delta t;\theta}(U_i) \ne \phi_{\Delta t}(U_i)$ for all $i$.
- **Lean 4 counterexample (`exists_mmd_evolved_cover_eq_zero_ne_image`)**:
  In [`NeighborhoodDynamics.lean`](Papers/arxiv_2605_14405/NeighborhoodDynamics.lean), on $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`):
  - Let $\mathcal{A} = \{e_0, e_1, e_2\}$ be the compact invariant set of canonical basis vectors with invariant Borel probability measure $\mu = \frac{1}{3}(\delta_{e_0} + \delta_{e_1} + \delta_{e_2})$ ($\mu(\mathcal{A}^c) = 0$), covered by the three nonempty open annular neighborhoods $U_i = \{x \in \mathbb{R}^3 \mid 1 < \|x - e_i\|_2 < 2\}$ for $i \in \{0, 1, 2\}$.
  - Let $\phi_{\Delta t}(x_0, x_1, x_2) = (x_2, x_0, x_1)$ (cyclic orthogonal permutation) and $\phi_{\Delta t;\theta}(x_0, x_1, x_2) = (x_2 + 2 x_0 x_1, x_0, x_1)$ (smooth shear diffeomorphism with smooth global inverse $(z_1, z_2, z_0 - 2 z_1 z_2)$), both preserving $\mu$.
  - Because $x_0 x_1 = 0$ on $\mathcal{A}$, $\phi_{\Delta t;\theta} = \phi_{\Delta t}$ $\mu$-a.e., so `populationMMDSq paperMixtureRQKernel ((Measure.map φ_θ μ).restrict (φ_θ '' U i)) ((Measure.map φ μ).restrict (φ '' U i)) = 0` for all $i \in \{0, 1, 2\}$.
  - However, $p = (1, 1, \frac{1}{2}) \in U_0 \cap U_1 \cap U_2$ satisfies $\phi_{\Delta t;\theta}(p) = (\frac{5}{2}, 1, 1) \notin \phi_{\Delta t}(U_i)$ for every $i \in \{0, 1, 2\}$, so $\phi_{\Delta t;\theta}(U_i) \ne \phi_{\Delta t}(U_i)$ for all $i$.
- **Amended theorem (`map_eq_of_mmd_evolved_cover_eq_zero`)**:
  Theorem 1 still applies without requiring $\phi_{\Delta t;\theta}(U_i) = \phi_{\Delta t}(U_i)$: whenever $\phi_{\Delta t}$ and $\phi_{\Delta t;\theta}$ are measurable embeddings (in particular diffeomorphisms or homeomorphisms), `restrict_map_image_eq_map_restrict` gives $\left.(g_\#\mu)\right|_{g(U_i)} = g_\#(\mu|_{U_i})$. Vanishing characteristic-kernel MMD between $\left.((\phi_{\Delta t;\theta})_\#\mu)\right|_{\phi_{\Delta t;\theta}(U_i)}$ and $\left.((\phi_{\Delta t})_\#\mu)\right|_{\phi_{\Delta t}(U_i)}$ therefore yields $(\phi_{\Delta t;\theta})_\#(\mu|_{U_i}) = (\phi_{\Delta t})_\#(\mu|_{U_i})$ for all $i$, and `map_eq_of_map_restrict_finCover_eq` recovers $(\phi_{\Delta t;\theta})_\#\mu = (\phi_{\Delta t})_\#\mu = \mu$ directly.

---

### 2. Permuted Parameter Tuple for the 3D Lorenz 63 System

- **Source location**: `arXiv:2605.14405v1`, Appendix B.2 (`neurips_2026.tex`, lines 497–502).
- **Statement in source**: The Lorenz 63 differential equations are written in lines 498–500 as
  $$\frac{d}{dt}\begin{bmatrix} x \\ y \\ z \end{bmatrix} = \begin{bmatrix} \sigma(y - x) \\ x(\rho - z) - y \\ xy - \beta z \end{bmatrix},$$
  and line 502 states: *"We use the canonical parameter values $(\rho, \sigma, \beta) = (10, \frac{8}{3}, 28)$."*
- **Note**: The canonical chaotic parameter values of Lorenz (1963) for these equations are $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$. Line 502 permutes the triple so that $(\sigma, \rho, \beta) = (\frac{8}{3}, 10, 28)$. At $(\sigma, \rho, \beta) = (\frac{8}{3}, 10, 28)$, the system is non-chaotic: the Rayleigh parameter $\rho = 10$ lies below the Hopf bifurcation threshold $\rho_H = \frac{\sigma(\sigma + \beta + 3)}{\sigma - \beta - 1} < 0$, and the symmetric butterfly equilibria $C^\pm = (\pm\sqrt{252}, \pm\sqrt{252}, 9)$ have Jacobian matrix $J(C^\pm)$ with
  $$\mathrm{tr}(J) = -\frac{95}{3} < 0, \quad \mathrm{tr}_2(J) = \frac{1064}{3} > 0, \quad \det(J) = -1344 < 0, \quad \det(J) - \mathrm{tr}(J)\,\mathrm{tr}_2(J) = \frac{88984}{9} > 0.$$
  By the cubic Routh–Hurwitz criterion, every eigenvalue of $J(C^\pm)$ has strictly negative real part (Hurwitz stability), making both butterfly equilibria asymptotically stable sinks rather than chaotic saddle-foci. Under the canonical values $(\sigma, \rho, \beta) = (10, 28, \frac{8}{3})$, $\mathrm{tr}(J) = -\frac{41}{3}$, $\mathrm{tr}_2(J) = \frac{304}{3}$, $\det(J) = -1440$, and $\det(J) - \mathrm{tr}(J)\,\mathrm{tr}_2(J) = -\frac{496}{9} < 0$, so $J(C^\pm)$ is not Hurwitz stable.
- **Lean 4 verification (`lorenz63_permuted_params_butterfly_hurwitzStable` and `lorenz63_canonical_params_butterfly_not_hurwitzStable`)**:
  In [`NeighborhoodDynamics.lean`](Papers/arxiv_2605_14405/NeighborhoodDynamics.lean), using the cubic matrix Routh–Hurwitz criterion `Matrix.isHurwitzStable_fin_three_iff_entries`, we prove `IsHurwitzStable` at the butterfly equilibrium for $(\sigma, \rho, \beta) = (\frac{8}{3}, 10, 28)$ and `¬ IsHurwitzStable` at the butterfly equilibrium for the canonical parameters `(lorenz63Sigma, lorenz63Rho, lorenz63Beta) = (10, 28, 8 / 3)` defined in [`ChaoticSystems.lean`](Papers/arxiv_2605_14405/ChaoticSystems.lean).

## Source & Attribution

- **Title**: *Watch your neighbors: Training statistically accurate chaotic systems with local phase space information*
- **Author(s)**: Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee
- **Copyright**: Copyright © 2026 Joon-Hyuk Ko, Andrus Giraldo, Deok-Sun Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14405 (`arXiv:2605.14405v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory contains a Lean 4 formalization of the mathematical foundations of Joon-Hyuk Ko, Andrus Giraldo, and Deok-Sun Lee, *"Watch your neighbors: Training statistically accurate chaotic systems with local phase space information"* (`arXiv:2605.14405v1`, `neurips_2026.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### What Is Formally Proved

1. **Autonomous ODE Dynamics & Physical Measures (Section 2)**:
   - Integral representation $\phi_T(u_0) = u_0 + \int_0^T f(u(t))\,dt$, forward semigroup law $\phi_{s+t} = \phi_t \circ \phi_s$, $n$-fold iterate identity $\phi_{nT} = \phi_T^{[n]}$, homeomorphism property of global bounded locally Lipschitz flows, pushforward invariance $(\phi_{nT})_\#\mu = (\phi_T^{[n]})_\#\mu = \mu$, and attractor integral reduction $\int_{\mathcal{A}} g\,d\mu = \int g\,d\mu$.
   - Formal definition `IsPhysicalMeasureOn` of physical measures with positive-Lebesgue-measure basins, general sufficient condition `isPhysicalMeasureOn_of_ergodic_genericBasin`, and explicit 3D Euclidean non-vacuity witness `exists_isPhysicalMeasureOn_threeD_witness`.
2. **Local Covering Uniqueness & Pushforward Invariance (Section 4, Theorem 1 & Appendix E)**:
   - Measure uniqueness `measure_eq_of_restrict_cover_eq`, `theorem_1`, and `theorem_1_finCover` for measures supported on $\mathcal{A}$ agreeing on restrictions to a countable or finite measurable cover $\{B_j\}$.
   - Local-to-global pushforward recovery `map_eq_of_restrict_image_cover_eq`, `measurePreserving_of_restrict_image_cover_eq`, `map_iterate_eq_of_restrict_image_cover_eq`, `map_eq_of_map_restrict_cover_eq`, and `map_eq_of_evolved_cover_eq`.
   - Open annular neighborhoods `annularNeighborhood` (Figure 1b), 3D Euclidean witness `exists_finiteAnnularCover_surrogate_eq`, and sharpness counterexample `exists_ne_of_restrict_cover_eq_without_compl_null`.
3. **Training Objectives & Second-Order Taylor Neighborhood ODE (Sections 3–4)**:
   - Trajectory loss `trajectoryLoss`, statistical loss `statisticalLoss`, neighborhood loss `neighborhoodLoss`, restricted-image neighborhood loss `neighborhoodLossRestrictedImage`, and empirical sample neighborhood loss `empiricalNeighborhoodLoss`, with nonnegativity and zero-loss characterization.
   - Coupled second-order Taylor neighborhood ODE `neighborhoodTaylorField`, $O(\|\omega\|^3)$ cubic remainder bound `taylor2_remainder_norm_le` ($\frac{M_3}{6}\|\omega\|^3$) for $C^3$ vector fields, exact zero-remainder theorem `quadratic_taylor2_exact`, exact trajectory reconstruction `reconstructed_solves_ode_of_quadratic`, and proofs that all three benchmark systems (Lorenz 63, hyperchaotic Chen, and Lorenz 96) are quadratic (`IsQuadraticVectorField`).
4. **Maximum Mean Discrepancy & Characteristic Kernels (Section 4 & Appendix D.2)**:
   - Population $\mathrm{MMD}^2$ (`populationMMDSq`), symmetry, Hilbert-space mean-embedding norm identity `populationMMDSq_eq_norm_sub_sq`, empirical V-statistic (`empiricalMMDSqV`), U-statistic (`empiricalMMDSqU`), and mixed estimator (`empiricalMMDSq`), V-statistic nonnegativity, paired-sample negative witness `exists_empiricalMMDSq_self_neg`, and exact unbiasedness `integral_empiricalMMDSq_eq_populationMMDSq`.
   - Rational quadratic kernel `rationalQuadraticKernel`, four-scale mixture kernel `paperMixtureRQKernel` ($\boldsymbol{\sigma} = (0.2, 0.5, 0.9, 1.3)$), Laplace–Gaussian scale-mixture integral identity, strict positive definiteness, and the characteristic property $\mathrm{MMD}^2(\kappa, \mu, \nu) = 0 \iff \mu = \nu$ (`eq_of_populationMMDSq_rationalQuadraticKernel_eq_zero`, `eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero`).
5. **Affine ODE Normalization, Chaotic Benchmarks & Evaluation Metrics (Appendices B & D)**:
   - Diffeomorphism and coordinatewise affine ODE normalization (`affineNormalize`, `affineDenormalize`, `affineNormalizedField`, `hasDerivAt_affineNormalize_of_hasDerivAt`, `fderiv_affineNormalizedField_apply`).
   - Full vector fields, continuous linear Jacobians, continuous bilinear Hessians, $C^\infty$ regularity, and equilibria for 3D Lorenz 63, 4D hyperchaotic Chen, and $d$-dimensional periodic Lorenz 96.
   - Trajectory NRMSE (`trajNRMSE`, `meanNRMSE`), guarded valid prediction time (`validPredictionTime`, `meanValidPredictionTime`), operator Frobenius norm (`frobeniusNormCLM`, `opNorm_le_frobeniusNormCLM`), relative vector field and Jacobian errors (`relVectorFieldError`, `relJacobianError`), coupled fundamental-matrix variational equation (`SolvesVariationalEq`, `hasDerivAt_variational_apply`, `solvesVariationalEq_at_equilibrium`), and Lyapunov spectrum error (`meanLyapunovSpectrum`, `meanAbsLyapunovError`).
6. **Verified Formalization notes & Repairs (`## Formalization Notes`)**:
   - Compiling counterexamples and amended theorems for two mathematical discrepancies in `arXiv:2605.14405v1` (`exists_mmd_evolved_cover_eq_zero_ne_image`, `map_eq_of_mmd_evolved_cover_eq_zero`, `lorenz63_permuted_params_butterfly_hurwitzStable`, and `lorenz63_canonical_params_butterfly_not_hurwitzStable`).

### Scope Boundaries (Empirical Experiments)

Sections 5–6 and Appendices A and C describe numerical simulations (`Tsit5` adaptive Runge–Kutta integration in `diffrax`), MLP Neural ODE training (`adabelief` on NVIDIA V100 GPUs), Sinkhorn divergence hyperparameter sweeps (`ott-jax`), and experimental figures/tables; these empirical software runs are outside formal mathematical proof scope.

## Module Structure

| Source Sections / Appendices | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Appendix B.1, Appendix B.2 | [`Papers/arxiv_2605_14405/ChaoticSystems.lean`](Papers/arxiv_2605_14405/ChaoticSystems.lean) | `affineNormalizedField`, `fderiv_affineNormalizedField_apply`, `lorenz63Field`, `lorenz63Jacobian`, `lorenz63Hessian`, `hyperchaoticChenField`, `lorenz96Field` |
| Section 4 (`theo:1`, `eqn: local objective`, Fig. 1b), Appendix E | [`Papers/arxiv_2605_14405/CoveringMeasure.lean`](Papers/arxiv_2605_14405/CoveringMeasure.lean) | `theorem_1`, `theorem_1_finCover`, `map_eq_of_restrict_image_cover_eq`, `map_eq_of_map_restrict_cover_eq`, `annularNeighborhood`, `exists_finiteAnnularCover_surrogate_eq` |
| Section 4 (`eqn: mmd`), Appendix D.2 | [`Papers/arxiv_2605_14405/MaximumMeanDiscrepancy.lean`](Papers/arxiv_2605_14405/MaximumMeanDiscrepancy.lean) | `populationMMDSq`, `empiricalMMDSq`, `integral_empiricalMMDSq_eq_populationMMDSq`, `rationalQuadraticKernel`, `paperMixtureRQKernel`, `eq_of_populationMMDSq_paperMixtureRQKernel_eq_zero` |
| Sections 2–4, Appendix D.1, D.3, D.4, Formalization notes | [`Papers/arxiv_2605_14405/NeighborhoodDynamics.lean`](Papers/arxiv_2605_14405/NeighborhoodDynamics.lean) | `IsPhysicalMeasureOn`, `trajectoryLoss`, `neighborhoodLoss`, `neighborhoodTaylorField`, `taylor2_remainder_norm_le`, `quadratic_taylor2_exact`, `trajNRMSE`, `validPredictionTime`, `frobeniusNormCLM`, `SolvesVariationalEq` |
| Root export | [`Papers/arxiv_2605_14405.lean`](Papers/arxiv_2605_14405/) | Exports all submodules under `Papers.arxiv_2605_14405` |
