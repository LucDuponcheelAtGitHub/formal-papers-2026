# Periodic Analogs of Multiple Black Holes Solutions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Omar E. Ortiz and Javier Peraza, *Periodic Analogs of Multiple Black Holes Solutions* (`arXiv:2602.22501v2`, `double_periodic_Kerr.tex`).

## Source & Attribution

- **Title**: *Periodic Analogs of Multiple Black Holes Solutions*
- **Author(s)**: Omar E. Ortiz, Javier Peraza
- **Copyright**: Copyright © 2026 Omar E. Ortiz, Javier Peraza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22501 (`arXiv:2602.22501v2`); arXiv gr-qc (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Dependencies

Canonical upstream carriers and theorems reused directly:

- `PaperLib.Analysis.Calculus.PlanarPartial`: planar partial derivatives (`partialFst`, `partialSnd`), mixed-partial symmetry (`partialFst_partialSnd_eq_partialSnd_partialFst`), and closed $1$-form rectangle integration (`rectPotential`, `exists_potential_of_closed_rect`).
- `PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic` (`TauCeti.PDE`): meridional half-plane (`meridionalHalfPlane`), cylindrical partials (`partialRho`, `partialZ`), axisymmetric Laplacian (`axisymmetricLaplacian`), and harmonicity (`IsAxisymmetricHarmonicOn`).
- `PaperLib.Analysis.Variational.NullLagrangian` (`TauCeti`): 1D Euler–Lagrange variational equivalence (`eulerLagrange1D`, `isActionStationary_iff_eulerLagrange1D`).
- `TauCeti.Analysis.Calculus.ParametricIntegral`: differentiation under interval integrals (`hasDerivAt_intervalIntegral_of_contDiffOn`).

## Mathematical Scope & Notes

1. **Weyl–Lewis–Papapetrou geometry and periodic multi-horizon data (Section 2)**:
   Formalizes the 4D Lorentzian coordinate metric (`wlpMetric`, explicit orthonormal frame diagonalization `wlpLorentzFrameMatrix_mul_wlpMetric_mul_transpose`), quadrature systems for $(\Omega, \gamma, q)$, integrability iff `Eq. (10)` (`isOmegaQuadrature_integrable_iff`), closedness of the $q$ $1$-form under the reduced Einstein system (`qOneForm_closed_of_isReducedEinstein`), equivalence between the axis regularity limit and $q(0, z) = 0$ (`tendsto_axis_regularity_iff`), horizon lapse collapse (`tendsto_horizon_eta_and_lapse`), `Definition 1` (`IsPeriodicStationaryAxisymmetric`), `Definition 2` (`IsZEvenAt`, `IsZOddAt`, `IsZShiftedOddAt`), even-$N$ reflection constraints (`even_horizon_reflection_params`), and non-vacuity via an explicit static two-horizon periodic Weyl potential (`stationary_two_horizon_nonvacuity`, with integrable $e^{\gamma_H}$ and positive horizon area proved in `intervalIntegrable_exp_periodicTwoHorizonGammaH` and `horizonArea_periodicTwoHorizonGammaH_pos`).

2. **Absence of struts (Proposition 1, `prop_no_struts`)**:
   Formalizes axis constancy and the rectangular contour cancellation argument in all regimes:
   - `equidistant_centers_of_sigma_even` and `equal_mass_of_sigma_even_odd_N` derive equidistant center spacing (and equal masses for odd $N$) directly from `Definition 1` and center $\sigma$-evenness.
   - `prop_no_struts_shifted_odd` and `prop_no_struts_odd` establish $q \to 0$ on every axis component unconditionally from reflection parities and $O(\rho)$ axial $1$-form bounds (`haxis_bd`).
   - `prop_no_struts_even_midpoints_odd_N` establishes $J_T = 0$, $J_i = 0$, center-evenness of $\omega$, and $q \to 0$ unconditionally for odd $N$.
   - `prop_no_struts_even_midpoints_energy` proves the arbitrary-$N$ (including even-$N$ counter-rotating) midpoint-even branch using the `Eq. (10)` energy-flux divergence identity (`ree2_energy_divergence_eq`) on `reflectedTwistDiff` under vanishing radial energy-flux boundary limits and an $O(\rho)$ axial $q_z$ bound, instantiated on the two-horizon witness in `prop_no_struts_nonvacuity`. As demonstrated by `midpoint_even_symmetry_alone_not_vanishing`, symmetry assumptions alone without `Eq. (10)` do not force vanishing of the vertical contour integral for even $N$.

3. **Asymptotics, Mass Formula, Smarr Identity & Variational Principle (Sections 2.2, 3, 4.1)**:
   - Formalizes the Kasner and Lewis `(I±), (II±), (III±)` reduced Einstein solutions and the `(III+)` leading-order Kasner asymptotic (`lewisIII_pos_kasner_asymptotic`), radial constancy of `komarMassFn` (`deriv_komarMassFn_eq_zero`, `komarMassFn_const`), the asymptotic mass limit (`komarMassFn_tendsto_atTop`), multi-horizon and single-horizon Smarr formulas (`smarr_formula_of_periodic_data`, `smarr_formula_of_const`, `smarr_formula_single_horizon`, jointly inhabited on the static two-horizon witness in `smarr_formula_nonvacuity`), integration-by-parts mass candidate (`komarMassFn_eq_ibp`), and outer $\sigma$ boundary condition consistency (`meanMassAsymptoticSigmaBC`). Note that `Eq. (29)` (`:450`) writes $J$ for the total angular momentum $J_T$ in the multi-horizon setting (`komarMassFn_eq_ibp` uses `J_T`).
   - Formalizes the Komar mass variational principle (`hasDerivAt_komarMassFunctional_sigma`, `hasDerivAt_komarMassFunctional_omega`, 2D du Bois–Reymond equivalence `isStationary_komarMassFunctional_iff_isReducedEinsteinOn`, and 1D reduction `isActionStationary_komarMass_iff_isReducedEinsteinOn`).

4. **Seeds, Parabolic Flow & Spectral Grid (Sections 3, 4.1–4.5)**:
   - Formalizes multi-horizon Dirichlet/Neumann axis twist constants (`zEven_axis_constants_eq`, `zOdd_axis_constants_eq`), `outerOmegaBC`, `doublePSPotential` (with $L$-periodicity, axisymmetric harmonicity, and $(8m/L)\ln\rho + O(1)$ asymptotic), truncated and infinite binary/multi-horizon Kerr seeds (`seedSigmaNd`, `seedOmegaNd`, `seedSigmaInf`, `seedOmegaInf`), the parabolic flow decomposition (`pfRhsSigma_decomp`, `pfRhsOmega_decomp`), and the Chebyshev-$\rho$ / uniform-$z$ collocation grid (`chebRho`, `unifZ`, `poles_midpoint_of_grid`).
   - Sections 4.2–4.5 numerical simulation convergence tests, parameter tables (Tables 1–4), and plots (`fig_*`, `smarr_*`, `eta_kasner_*`, `shaded_ergosphere_*`, `bsigma_*`, `sigma_*`), as well as the heuristic $D \to 0$ physical discussion and cited open Boost conjecture ($\alpha = 2$) in Section 5, are empirical/heuristic commentary rather than theorems proved in the source paper and are not formalized as theorem claims.

5. **Statement Discrepancies**:
   Compiled-source sign, exponent, factor, and variable-shift discrepancies are documented with standalone formal counterexamples under standard Lean axioms in [Formalization Notes](#formalization-notes).

## Module Inventory

| Module | Summary | Key Declarations |
| :--- | :--- | :--- |
| [`WlpMetric.lean`](Papers/arxiv_2602_22501/WlpMetric.lean) | WLP metric, `(1, 3)` frame, quadratures, `REE1`/`REE2`, axis/horizon limits | `wlpMetric`, `wlpLorentzFrameMatrix_mul_wlpMetric_mul_transpose`, `isOmegaQuadrature_integrable_iff`, `qOneForm_closed_of_isReducedEinstein`, `tendsto_axis_regularity_iff` |
| [`PeriodicRod.lean`](Papers/arxiv_2602_22501/PeriodicRod.lean) | Single-rod Weyl potential, integral form, dipole decay, harmonicity | `rodPot`, `rodPot_eq_intervalIntegral`, `isAxisymmetricHarmonicOn_rodPot` |
| [`PeriodicRodSeries.lean`](Papers/arxiv_2602_22501/PeriodicRodSeries.lean) | Periodic Weyl rod series convergence, $C^2$ regularity, harmonicity | `periodicRod`, `contDiffOn_periodicRod`, `isAxisymmetricHarmonicOn_periodicRod` |
| [`PeriodicRodBoundary.lean`](Papers/arxiv_2602_22501/PeriodicRodBoundary.lean) | Periodicity, reflection symmetry, axis/horizon bounds, log asymptotics | `periodicRod_add_period`, `tendsto_horizon_mul_partialRho_periodicRod`, `tendsto_axis_partialRho_periodicRod`, `periodicRod_asymp_log` |
| [`StationaryData.lean`](Papers/arxiv_2602_22501/StationaryData.lean) | Multi-horizon geometry, `Definition 1`, `Definition 2`, $N=2$ witness | `PeriodicHorizons`, `IsPeriodicStationaryAxisymmetric`, `IsZEvenAt`, `IsZOddAt`, `even_horizon_reflection_params`, `periodicHorizonsTwoWitness` |
| [`PeriodicTwoHorizon.lean`](Papers/arxiv_2602_22501/PeriodicTwoHorizon.lean) | Explicit $N=2$ periodic Schwarzschild data and joint non-vacuity | `periodicTwoHorizonSigma`, `periodicTwoHorizonQ`, `intervalIntegrable_exp_periodicTwoHorizonGammaH`, `horizonArea_periodicTwoHorizonGammaH_pos`, `stationary_two_horizon_nonvacuity` |
| [`NoStruts.lean`](Papers/arxiv_2602_22501/NoStruts.lean) | `Proposition 1` (`prop_no_struts`), energy method, $N=2$ counterexample | `prop_no_struts_shifted_odd`, `prop_no_struts_odd`, `prop_no_struts_even_midpoints_odd_N`, `prop_no_struts_even_midpoints_energy`, `prop_no_struts_nonvacuity` |
| [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean) | Kasner & Lewis `(I±)–(III±)`, Komar mass constancy, Smarr, IBP | `kasnerExponents_of_harmonic_coord`, `isReducedEinstein_lewisI`, `isReducedEinstein_lewisII`, `isReducedEinstein_lewisIII`, `deriv_komarMassFn_eq_zero`, `smarr_formula_of_periodic_data`, `komarMassFn_eq_ibp` |
| [`SmarrWitness.lean`](Papers/arxiv_2602_22501/SmarrWitness.lean) | Static $N=2$ joint non-vacuity witness for Smarr identity | `periodicTwoHorizonGammaH_const_left`, `periodicTwoHorizonGammaH_eq_const`, `periodicTwoHorizonSigma_rho_partialRho_bound`, `smarr_formula_nonvacuity` |
| [`VariationalPrinciple.lean`](Papers/arxiv_2602_22501/VariationalPrinciple.lean) | Komar mass functional first variations, 2D du Bois–Reymond & 1D EL | `komarMassFunctional`, `hasDerivAt_komarMassFunctional_sigma`, `hasDerivAt_komarMassFunctional_omega`, `isStationary_komarMassFunctional_iff_isReducedEinsteinOn`, `isActionStationary_komarMass_iff_isReducedEinsteinOn` |
| [`VariationalAndFlow.lean`](Papers/arxiv_2602_22501/VariationalAndFlow.lean) | Multi-horizon BCs, double PS & Kerr seeds, parabolic flow, spectral grid | `zEven_axis_constants_eq`, `zOdd_axis_constants_eq`, `doublePSPotential`, `seedSigmaInf_add_period`, `pfRhsSigma_decomp`, `pfRhsOmega_decomp`, `poles_midpoint_of_grid` |

## Formalization Notes

The following discrepancies were observed in the compiled source text `double_periodic_Kerr.tex` (`arXiv:2602.22501v2`, *Periodic Analogs of Multiple Black Holes Solutions* by Omar E. Ortiz and Javier Peraza) during formalization. Each entry records the exact source location, compares the literal printed expression with the consistent mathematical form, and cites a standalone formal counterexample or disproof theorem verified strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Horizon null generator sign under `+2 W dt dφ`, `W = η Ω` (`double_periodic_Kerr.tex:130, 139, 270`)**:
   - *Literal text*: `:130` (`Eq. (1)`) writes $ds^2 = -V\,dt^2 + 2 W\,dt\,d\phi + \eta\,d\phi^2 + e^{2u}(d\rho^2 + dz^2)$, `:139` (`Eq. (3)`) writes $W = \eta\,\Omega$, and `:270` states that $\chi = \partial_t + \Omega_H \partial_\phi$ is a null generator of the horizon.
   - *Repaired form*: With $+2 W\,dt\,d\phi$ and $W = \eta\,\Omega$, $g(\partial_t + c\,\partial_\phi, \partial_t + c\,\partial_\phi) = -\rho^2/\eta + \eta(c + \Omega)^2$, so $\partial_t - \Omega_H \partial_\phi$ is null at the horizon $\rho = 0$ (or equivalently $W = -\eta\,\Omega$ makes $\partial_t + \Omega_H \partial_\phi$ null). The literal $\chi = \partial_t + \Omega_H \partial_\phi$ gives squared norm $-\rho^2/\eta + 4\eta\Omega_H^2 \neq 0$ whenever $\eta > 0$ and $\Omega_H \neq 0$ at $\rho = 0$.
   - *Formal witness*: `Papers.arxiv_2602_22501.wlpNullGenerator_norm_erratum` in [`WlpMetric.lean`](Papers/arxiv_2602_22501/WlpMetric.lean).

2. **Sign in the horizon boundary condition for `σ` (`double_periodic_Kerr.tex:232, 278`)**:
   - *Literal text*: `:232` and `:278` require $\rho\,\partial_\rho \sigma \to 2$ on $H \setminus (H \cap \mathcal{A})$.
   - *Repaired form*: $\rho\,\partial_\rho \sigma \to -2$, matching `:427` ($\partial_\rho(\sigma + 2\ln\rho) = 0$). Since $\eta = \rho^2 e^\sigma$ and lapse $N = e^{-\sigma/2}$, the literal $\sigma(\rho, z) = 2\ln\rho$ satisfies $\rho\,\partial_\rho\sigma = 2$ everywhere on $\{\rho > 0\}$ yet yields $\eta = \rho^4 \to 0$ and $N = \rho^{-1} \to +\infty$ as $\rho \to 0^+$.
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_horizon_bc_lapse_blows_up` in [`WlpMetric.lean`](Papers/arxiv_2602_22501/WlpMetric.lean) (repaired in `IsPeriodicStationaryAxisymmetric` in [`StationaryData.lean`](Papers/arxiv_2602_22501/StationaryData.lean)).

3. **Coefficient of `σ` in the conformal factor `γ` (`double_periodic_Kerr.tex:245`)**:
   - *Literal text*: `:245` states $\gamma = q + \ln\rho + \frac{1}{2}\sigma$.
   - *Repaired form*: $\gamma = q + \ln\rho + \sigma$ (`wlpGamma`). Together with $e^{2u} = e^{2\gamma}/\eta$ (`:141`), $\eta = \rho^2 e^\sigma$ (`:142`), and $q = u - \sigma/2$ (`:177`), the literal formula gives $e^{2\gamma}/\eta = e^{2q} \neq e^{2u}$ whenever $\sigma \neq 0$ and violates the quadrature `Eq. (8)` (`:148–150`).
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_def1_gamma_inconsistent` in [`WlpMetric.lean`](Papers/arxiv_2602_22501/WlpMetric.lean).

4. **Spatial quotient metric coordinate typo (`double_periodic_Kerr.tex:259`)**:
   - *Literal text*: `:259` writes $h = \eta\,d\rho^2 + \frac{1}{\eta}\mathfrak{q}$ where $\mathfrak{q} = e^{2\gamma}(d\rho^2 + dz^2)$ (`:243`).
   - *Repaired form*: $h = \eta\,d\phi^2 + \frac{1}{\eta}\mathfrak{q}$ (`wlpSpatialMetric`), since the $d\rho^2$ term duplicates the first summand of $\mathfrak{q}$ and leaves the $S^1_\phi$ fiber coordinate unrepresented, making the $(\rho, z, \phi)$ matrix singular ($\det = 0$).
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_spatial_metric_degenerate` in [`WlpMetric.lean`](Papers/arxiv_2602_22501/WlpMetric.lean).

5. **Center-shift variable in Definition 2 (`double_periodic_Kerr.tex:286, 290`)**:
   - *Literal text*: `:286` defines $\omega$-even ($\sigma$-even) with respect to $z_0$ as $\omega(z - z_0) = \omega(-z + z_0)$ and `:290` defines $\omega$-odd as $\omega(z - z_0) = -\omega(-z + z_0)$.
   - *Repaired form*: $\omega(z_0 + \delta) = \pm\omega(z_0 - \delta)$ (`IsZEvenAt`, `IsZOddAt`). Setting $u = z - z_0$ transforms the literal equations to $f(u) = \pm f(-u)$, which test parity around $0$ independently of $z_0$; for instance, $\cos z$ satisfies the literal evenness equation for $z_0 = \pi/4$ while failing symmetry around $\pi/4$.
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_def2_ignores_center` in [`StationaryData.lean`](Papers/arxiv_2602_22501/StationaryData.lean).

6. **Even-`N` midpoint-even branch of Proposition 1 (`double_periodic_Kerr.tex:309, 315`)**:
   - *Literal text*: Proposition 1 (`:305–327`) concludes $q = 0$ on the axis from $\sigma$-evenness at centers $z_i$ and $\omega$-evenness at midpoints $(z_{i+1} + z_i)/2$ without invoking `Eq. (10)` (and `:315`'s proof prose says this corresponds to "otherwise identical parameters", whereas for even $N$ center $\sigma$-evenness only forces alternating half-lengths $m_{k+1} = m_{k-1}$).
   - *Repaired form*: While odd $N$ plus periodicity algebraically forces equal half-lengths and center-evenness of $\omega$ (`prop_no_struts_even_midpoints_odd_N`), for even $N$ (including $N = 2$) symmetry at centers and midpoints alone does not force $\omega$ to be shifted-odd at $z_i$ or make the vertical integral $\int q_z\,dz$ vanish. Adding `Eq. (10)` (`IsReducedEinsteinOn`), vanishing radial energy-flux limits at $\rho \to 0^+$ and $\rho \to +\infty$ (`hflux_eps`, `hflux_R`, ruling out growing solutions on $(0,\infty)\times S^1$), and an $O(\rho)$ axial $q_z$-bound (`haxis_bd`, passing $\int q_z\,dz \to 0$) yields shifted-oddness around every $z_k$ and $q \to 0$ on every axis component without requiring equal horizon half-lengths (`prop_no_struts_even_midpoints_energy`, jointly witnessed by `prop_no_struts_nonvacuity`).
   - *Formal witness*: `Papers.arxiv_2602_22501.midpoint_even_symmetry_alone_not_vanishing` in [`NoStruts.lean`](Papers/arxiv_2602_22501/NoStruts.lean) constructs an explicit $N=2$ pair with $\sigma = 0$ ($8$-periodic and $z$-even at each center) and $\omega(\rho, z) = \rho^4(\cos(\pi z/4) + \cos(\pi z/2))$ ($C^2$, $8$-periodic, midpoint-$z$-even, with $\omega \to 0$ and $\partial_\rho\omega \to 0$ at $\rho \to 0^+$) showing that symmetry and $\omega$-boundary conditions alone without `Eq. (10)` do not force shifted-oddness or $\int_0^4 q_z(1, z)\,dz = 0$ (here $\int_0^4 q_z(1, z)\,dz = -4 \neq 0$).

7. **Missing factor of `2` in Kasner `dφ²` exponents (`double_periodic_Kerr.tex:336, 345`)**:
   - *Literal text*: `:336` writes $t^{p_3}\,d\phi^2$ and `:345` writes $\rho^{p_3}\,d\phi^2$ alongside $t^{2p_0}, t^{2p_1}, t^{2p_2}$ and $\rho^{2p_1}, \rho^{2p_0}, \rho^{2p_2}$ under `Eq. (20)` (`:340`).
   - *Repaired form*: $t^{2 p_3}\,d\phi^2$ and $\rho^{2 p_3}\,d\phi^2$. With $p_2 = p_0$ and $\alpha = 2 p_1$, `:340` yields $2 p_3 = 2 - \alpha$ (`kasnerExponents_of_harmonic_coord`), matching `:351`'s $\rho^{2-\alpha}\,d\phi^2$, whereas $p_3 = 1 - \alpha/2 \neq 2 - \alpha$.
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_kasner_phi_exponent_erratum` in [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean).

8. **Exponent sign in Kasner conformal factor (`double_periodic_Kerr.tex:351`)**:
   - *Literal text*: `:351` writes $g_K = -\rho^\alpha\,dt^2 + \rho^{\alpha(2-\alpha)/2}(d\rho^2 + dz^2) + \rho^{2-\alpha}\,d\phi^2$.
   - *Repaired form*: $\rho^{\alpha(\alpha - 2)/2}(d\rho^2 + dz^2)$, matching `:369` ($\rho^{\alpha^2/2 - \alpha}$). Solving `Eq. (20)` with $p_2 = p_0$ gives $2p_0 = \alpha(\alpha - 2)/2$ and solving `Eq. (14)` for $\sigma = -\alpha\ln\rho$ gives $q = (\alpha^2/4)\ln\rho$ and $e^{2u} = \rho^{\alpha(\alpha - 2)/2}$, which disagrees with $\rho^{\alpha(2-\alpha)/2}$ for every $\alpha \in (0, 2)$ and $\rho > 1$.
   - *Formal witness*: `Papers.arxiv_2602_22501.kasner_wlp_expTwoU_erratum` in [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean).

9. **Missing square root in horizon surface gravity (`double_periodic_Kerr.tex:393`)**:
   - *Literal text*: `:393` writes $\kappa = -\frac{1}{2}|\nabla_\mu \xi_\nu|^2|_{\mathcal{H}}$.
   - *Repaired form*: $\kappa^2 = -\frac{1}{2}|\nabla_\mu \xi_\nu|^2|_{\mathcal{H}}$, i.e. $\kappa = \sqrt{-\frac{1}{2}|\nabla_\mu \xi_\nu|^2|_{\mathcal{H}}}$. Without the square root, the right-hand side evaluates to $\kappa^2$, which differs from $\kappa$ whenever $\kappa \notin \{0, 1\}$.
   - *Formal witness*: `Papers.arxiv_2602_22501.literal_kappa_missing_sqrt_erratum` in [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean).

10. **Omitted minus sign in radial quadrature for `Ω` (`double_periodic_Kerr.tex:457`)**:
    - *Literal text*: `:457` writes $\Omega(\rho, \tau) = \int_{\rho_{\mathrm{MAX}}}^\rho \frac{\rho'}{\eta^2}\partial_z\omega\,d\rho'$.
    - *Repaired form*: $\Omega(\rho, \tau) = -\int_{\rho_{\mathrm{MAX}}}^\rho \frac{\rho'}{\eta^2}\partial_z\omega\,d\rho'$, matching `Eq. (7)` (`:146`, $\Omega_\rho = -\rho\,\omega_z/\eta^2$). With $\sigma = 0$ and $\omega(\rho, z) = z$, the literal integral gives $\partial_\rho \Omega_{\mathrm{lit}}(1, 0) = +1 \neq -1$.
    - *Formal witness*: `Papers.arxiv_2602_22501.literal_omega_at_tau_sign_erratum` in [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean).

11. **Sign of the asymptotic Kerr falloff cancelled in `σ_r` (`double_periodic_Kerr.tex:570`)**:
    - *Literal text*: `:570` remarks that subtracting $\frac{4M}{nL}$ in `Eq. (43)` (`:560–563`) cancels a divergent term $-\frac{2M}{\sqrt{(x - nL)^2 + \rho^2}}$.
    - *Repaired form*: Under the metric convention $\eta = \rho^2 e^\sigma$ and $V = e^{-\sigma}$ at infinity, $\sigma_0$ decays as $+2M/r$ rather than $-2M/r$; the subtraction $-\frac{4M}{nL}$ cancels $+2M/\sqrt{(z - nL)^2 + \rho^2} + 2M/\sqrt{(z + nL)^2 + \rho^2}$, whereas adding two $-2M/r$ terms to $-4M/(nL)$ produces a divergent harmonic tail.
    - *Formal witness*: `Papers.arxiv_2602_22501.seedDecaySignNote` in [`VariationalAndFlow.lean`](Papers/arxiv_2602_22501/VariationalAndFlow.lean).

12. **Omitted square on `|∂ω_±|` in decomposed parabolic flow (`double_periodic_Kerr.tex:577–578`)**:
    - *Literal text*: `:577–578` writes $\frac{e^{-2\sigma_-}|\partial\omega_-|}{\rho^4}(e^{-2(\bar{\sigma}+\sigma_++\sigma_r)}-1) + \frac{e^{-2\sigma_+}|\partial\omega_+|}{\rho^4}(e^{-2(\bar{\sigma}+\sigma_-+\sigma_r)}-1)$.
    - *Repaired form*: Replace $|\partial\omega_\pm|$ with $|\partial\omega_\pm|^2$ (`barSigmaRhsRepaired`), matching `Eq. (41)` (`:530`) and `Eq. (9)` (`:156`). Evaluating on an explicit smooth Ehlers-type solution to `Eqs. (9)–(10)` shows that the unsquared expression disagrees with `pfRhsSigma`.
    - *Formal witness*: `Papers.arxiv_2602_22501.literal_bar_sigma_eq_missing_square` in [`VariationalAndFlow.lean`](Papers/arxiv_2602_22501/VariationalAndFlow.lean).

### Regularity and Dominated-Convergence Hypotheses

- In [`NoStruts.lean`](Papers/arxiv_2602_22501/NoStruts.lean), the contour-limit conclusions of `Proposition 1` (`prop_no_struts_shifted_odd`, `prop_no_struts_odd`, `prop_no_struts_even_midpoints_odd_N`, and `prop_no_struts_even_midpoints_energy`) make explicit the uniform $O(\rho)$ axial $1$-form bound `haxis_bd` on compact subintervals of each axis component needed to pass $\int q_z\,dz \to 0$ as $\rho \to 0^+$.
- In [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean), `smarr_formula_of_periodic_data` (and its specializations `smarr_formula_of_const` and `smarr_formula_single_horizon`) make explicit the minimal regularity, boundary-limit, and dominated-convergence hypotheses left implicit in Section 2.2 (`:376–395`): interior placement of the period interval (`h0`, `hL`), $C^1$ regularity of $\Omega$ on `meridionalHalfPlane` (`hΩ_cd`), constant surface gravity $\kappa_i e^{\gamma_{H,i}(z)} = 1$ on each open horizon component `Ioo (southPole ph i) (northPole ph i)` (`hκ`), horizon limit $\Omega(\rho, z) \to \Omega_{H,i}$ (`hΩ_lim`), near-axis uniform bound $|\Omega| \le C_\Omega$ (`hΩ_bd`), vanishing axis-gap limit $\Omega\,\partial_z\omega \to 0$ (`hgap_lim`), and interval-integrable dominating bounds for $|\rho\,\partial_\rho\sigma|$ (`hσ_bd`) and $|\partial_z\omega|$ (`hωz_bd`) near $\rho = 0$.
- Joint non-vacuity of these standing, flux, and dominated-convergence hypotheses is verified explicitly on the static two-horizon periodic Schwarzschild solution (`N = 2`, `M = 2`, `J = 0`, `Ω = 0`) in `prop_no_struts_nonvacuity` ([`NoStruts.lean`](Papers/arxiv_2602_22501/NoStruts.lean)) and `smarr_formula_nonvacuity` ([`SmarrWitness.lean`](Papers/arxiv_2602_22501/SmarrWitness.lean)).


### Additional Notation Notes

- At line `:450`, $2\Omega(\rho, \tau) J|_{z = -L/2}$ uses $J$ (from the single-horizon formula) to denote the total angular momentum $J_T = \frac{1}{8}(\omega(\rho, L/2) - \omega(\rho, -L/2))$; `komarMassFn_eq_ibp` in [`AsymptoticsAndMass.lean`](Papers/arxiv_2602_22501/AsymptoticsAndMass.lean) states this identity directly in terms of `J_T`.
- At lines `:504–516`, the static double-periodic Schwarzschild potential $u_{\mathrm{PS}}$ uses the convention $u_0 = \ln V_0 = -\sigma_0 = -\mathrm{rodPot}\,m$ with Schwarzschild Weyl rod half-length $m = M$ (matching the series counterterm $+4M/(nL)$ and asymptotic $u_{\mathrm{PS}} = \frac{8M}{L}\ln\rho + O(1)$, distinct from the meridional conformal exponent $u$ in `(4)`), giving `doublePSPotential L m (ρ, z) = -(periodicRod L m (ρ, z + L / 4) + periodicRod L m (ρ, z - L / 4))` with asymptotic $\frac{8m}{L}\ln\rho + O(1)$ (`doublePSPotential` and `doublePSPotential_asymp_log` in [`VariationalAndFlow.lean`](Papers/arxiv_2602_22501/VariationalAndFlow.lean)).
