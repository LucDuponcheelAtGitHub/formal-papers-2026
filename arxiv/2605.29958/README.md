# Lattice Brownian Bees with Cooperative Reproduction (`arXiv:2605.29958v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Lattice Brownian bees with cooperative reproduction: steady states, collapse, and spreading*
- **Author(s)**: Ohad Vilk, Baruch Meerson
- **Copyright**: Copyright © 2026 Ohad Vilk, Baruch Meerson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29958 (`arXiv:2605.29958v2`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, theorems, exact identities, linear stability proofs, matched-asymptotic reductions, and Table 1 parameter bounds in `main1.tex` (`arXiv:2605.29958v2`), in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All declarations are isolated in `namespace Papers.arxiv_2605_29958` and built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (Euler beta and regularized incomplete beta functions, Weierstrass elliptic `℘` on period pairs, Jacobi elliptic functions and Legendre `K`, Gauss hypergeometric continuation `₂F₁`, Sturm–Picone comparison, Picard–Lindelöf / Grönwall ODE theory, Gaussian integrals, and the negative-branch Lambert `W_{-1}` function).

## Formalization Notes

- **Elliptic parameter vs. modulus convention (Section 3.4)**: In Section 3.4 of the paper, `K(1/2)` and `cn(z | 1/2)` are written using the elliptic parameter $m = k^2 = 1/2$, whereas `TauCeti.Real.legendreK` and `TauCeti.Real.jacobiCn` take the elliptic modulus $k = 1/\sqrt{2}$; the formalization uses `1 / Real.sqrt 2` throughout (`integralI1_three_eq_legendreK`, `isSteadyState_k3_jacobiCn`).
- **Numerical and empirical sections**: In Section 3.2 and Table 1, excluding nonnegative even-sector eigenvalues ($\sigma_0 < 0$) for general $1 < k < 3$ (e.g., $k = 2$) is established by numerical shooting in the source paper, alongside numerical BDF/Newton hydrodynamic solver experiments (Appendix A), Gillespie Monte Carlo simulations (Appendix B), numerical shooting plots for the $k=3$ nonlinear eigenvalues $\gamma,\beta$ (Section 3.4, Fig. 3), and empirical simulation figures (Figs. 1–6). All analytical equations, conservation identities, steady-state formulas, odd-sector and $k = 1$ stability proofs, shooting formulations, `J(0)` mass-slope identity, $k > 3$ analytical instability, $1 \le k < 3$ negative even-eigenmode existence (`exists_neg_eigenmode_of_lt_three`), and asymptotic laws are proved in full.

## Module Inventory

Root umbrella module: [`Papers/arxiv_2605_29958.lean`](Papers/arxiv_2605_29958/)

1. **[`Defs.lean`](Papers/arxiv_2605_29958/Defs.lean)** — *Microscopic Dynamics, Hydrodynamic PDEs & Dimensional Rescaling (Sec. 2, Sec. 3.1, App. A–B)*
   - Lattice Gillespie model (`totalParticles`, `coopPropensity`, `coopPropensity_eq_choose`, `totalHopRate`, `totalRxnRate`, `totalEventRate`, `farthestSites`, `hopStep`, `birthRemoveStep`), with exact particle-number conservation (`totalParticles_hopStep`, `totalParticles_birthRemoveStep`, `farthestSites_add_single_eq`).
   - Hydrodynamic free-boundary problem (`IsFreeBoundarySol`, `IsEvenFreeBoundarySol`), fixed-domain rescaled PDE (`IsRescaledPDE`), characteristic scales (`charLength`, `charTime`, `charTime_mul_div_charLength_sq`, `charTime_mul_lam_div_charLength_pow`), dimensional rescaling (`isFreeBoundarySol_scale_iff`, `isFreeBoundarySol_rescale_iff`, `isFreeBoundarySol_k3_scale_invariance`), and steady-state BVP (`IsSteadyState`, `evenExt`, `integral_evenExt`, `isSteadyState_k1_cosine`).

2. **[`SteadyStateGeneral.lean`](Papers/arxiv_2605_29958/SteadyStateGeneral.lean)** — *General Steady-State Theory (Sec. 3.1, Table 1)*
   - First integral (`steadyState_first_integral`), strict monotonicity (`steadyState_strictAntiOn`, `steadyState_derivWithin_neg`), and Euler beta integrals (`integralI1`, `integralI2`, `integralI1_eq_beta`, `integralI2_eq_beta`, `integralI1_one`, `integralI2_one`, `integralI2_three`).
   - Exact width and mass constraints (`steadyState_halfWidth_eq`, `steadyState_mass_eq`), regularized incomplete beta inversion (`steadyState_regularizedIncompleteBeta_eq`, `steadyState_eq_inverseRegularizedIncompleteBeta`), and canonical profile construction (`canonicalSteadyProfile`, `isSteadyState_canonicalSteadyProfile`).
   - Existence and uniqueness dichotomy (`existsUnique_isSteadyState_of_ne_three` for $k \ne 3$), critical family at $k = 3$ (`k3_steadyState_exists_iff_criticalAlpha`, `k3_canonicalSteadyProfile_isSteadyState`), and $k = 1$ cosine uniqueness (`isSteadyState_k1_unique`).

3. **[`SteadyStateSpecial.lean`](Papers/arxiv_2605_29958/SteadyStateSpecial.lean)** — *Special Steady-State Representations for `k = 2, 3, 4` (Sec. 3.3–3.5)*
   - `k = 2`: equianharmonic Weierstrass lattice `equianharmonicL` with $g_2 = 0$, $g_3 = -\phi_m^3/54$, half-period `equianharmonicHalfPeriod`, profile `weierstrassK2Profile`, equivalence with the canonical solution (`weierstrass_k2_profile_eq`), and physical-unit rescaling (`k2_physical_params`).
   - `k = 3`: critical ratio `criticalAlpha` ($\pi^2/2$), `integralI1_three_eq_legendreK`, Jacobi `cn` second-order ODE (`hasDerivAt_deriv_jacobiCn`), continuous family of steady states (`isSteadyState_k3_jacobiCn`), and canonical agreement (`k3_jacobiCn_eqOn_canonical`).
   - `k = 4`: rescaled parameters `phiM4`, `rho4` and physical-unit scaling (`k4_physical_params`).

4. **[`TableBounds.lean`](Papers/arxiv_2605_29958/TableBounds.lean)** — *Certified Rational Bounds for Table 1 (Sec. 3.1, Sec. 3.3–3.5)*
   - Desingularized change of variables $w = 1 - t^2$ and monotone Riemann sums certifying `0.22 < phiM2 < 0.23`, `3.5 < rho2 < 3.7`, `4.93 < criticalAlpha < 4.94`, `1.84 < K(1/√2) < 1.87`, `5.3 < phiM4 < 5.55`, and `0.15 < rho4 < 0.165` (`table1_bounds`).

5. **[`LinearStability.lean`](Papers/arxiv_2605_29958/LinearStability.lean)** — *Linear Stability and Spectral Analysis (Sec. 3.2, App. C)*
   - Linearized eigenvalue problem (`IsLinearEigenmode`, `IsHalfLineEigenSol`), compatibility condition $\delta L = -v(L)/u_s'(L)$ (`boundaryDisplacement_compat`), and parity decomposition (`evenPart`, `oddPart`).
   - Odd-sector stability $\sigma < 0$ for all $k \ge 1$ via Sturm–Picone comparison (`odd_eigenvalue_neg`, `isLinearEigenmode_odd_neg`).
   - Exact `k = 1` spectrum $\sigma_n = \lambda(1 - 4n^2)$ (`k1_even_eigenvalues_iff`, `k1_cos_isLinearEigenmode`, `k1_odd_eigenvalues_iff`, `k1_linearly_stable`).
   - Shooting problem `IsShootingPair` / `shootingPair` / `shootingSol` / `shootingJ`, continuity (`shootingJ_continuous`), mass-slope identity $J(0) = \frac{1}{2} M'(A_*) = \frac{3-k}{4 A_*}$ (`shootingJ_zero_eq`), large-$\sigma$ positivity (`shootingJ_pos_of_large`), linear instability for $k > 3$ (`exists_pos_eigenmode_of_three_lt`), and existence of a negative even eigenvalue for $1 \le k < 3$ (`exists_neg_eigenmode_of_lt_three`).

6. **[`CubicDynamics.lean`](Papers/arxiv_2605_29958/CubicDynamics.lean)** — *Marginal Cubic Dynamics `k = 3` and Rescaled PDE (Sec. 3.4, App. A)*
   - Self-similar ansatz `selfSimilarDensity`, scaling-profile BVPs (`IsSelfSimilarScaleProfile`, `IsCollapseScaleProfile`, `IsExpansionScaleProfile`), and PDE-to-ODE equivalences (`isEvenFreeBoundarySol_selfSimilar_collapse_iff`, `isEvenFreeBoundarySol_selfSimilar_expansion_iff`).
   - Exact dynamical scalings for collapse (`collapseSupport_eq`, `collapsePeak_eq`) and expansion (`expansionSupport_eq`, `tendsto_expansionSupport_div_sqrt`, `tendsto_expansionPeak_div_rpow`).
   - General Appendix A fixed-domain rescaling equivalence (`isEvenFreeBoundarySol_iff_isRescaledPDE`, `isRescaledPDE_iff_isEvenFreeBoundarySol`).

7. **[`QuarticCollapse.lean`](Papers/arxiv_2605_29958/QuarticCollapse.lean)** — *Matched-Asymptotic Collapse for `k = 4` (Sec. 3.5.1)*
   - Exact outer rescaled PDE (`outerRescaledDensity`, `exact_outer_pde_iff`), hypergeometric shape integral `outerShapeIntegral` (`outerShapeIntegral_eq_ordinaryHypergeometricPfaff`, `outerShapeIntegral_eq_ordinaryHypergeometric`), leading outer profile `outerLeadingProfile`, collapse rate `outerCollapseRate`, and ODE uniqueness (`eq_outerLeadingProfile_of_ode`, `eq_outerLeadingProfile_of_ode_nonneg`).
   - Finite-time support and $r$-independent peak scalings (`collapse_halfWidth_eq`, `collapse_peak_density_eq`, `outerRescaledDensity_peak_eq`).
   - Diffusive boundary layer (`boundaryLayerProfile`, `boundaryLayerDensity`, `eq_boundaryLayerProfile_of_ode`, `exact_boundaryLayer_pde_iff`) and overlap matching (`tendsto_outer_sub_boundaryLayer_overlap`).

8. **[`QuarticSpreading.lean`](Papers/arxiv_2605_29958/QuarticSpreading.lean)** — *Diffusive Spreading and Logarithmic Boundary Asymptotics for `k = 4` (Sec. 3.5.2, App. D)*
   - Moving-endpoint Leibniz rule (`hasDerivAt_integral_moving_endpoints`) and exact flux-source mass balance (`mass_balance_flux_source_eq`, `mass_balance_flux_source_k4_eq`).
   - Gaussian heat-kernel evaluations (`gaussianDensity`, `gaussianDensity_solves_heat`, `integral_gaussianDensity`, `variance_gaussianDensity`, `lam_mul_integral_gaussianDensity_pow_four`, `gaussianBoundaryFlux_eq`, `gaussian_flux_eq_source_iff`).
   - Exact transcendental balance root via `Real.lambertWM1` (`spreadingBoundaryCoeff`, `spreadingBalance_eq_iff_lambertWM1`, `existsUnique_spreadingBalance_ge_sqrt_two`) and long-time logarithmic asymptotics $a(t)^2 / (2\ln t) \to 1$ and $L(t)/\sqrt{2Dt\ln t} \to 1$ (`tendsto_spreadingCoeff_sq_div_two_log`, `tendsto_spreadingBoundary_div_log_asymptotic`).
