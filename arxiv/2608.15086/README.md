# The 3D Critical Zakharov--Kuznetsov Equation: Blow-Up and Soliton Dynamics (`arxiv-2608.15086`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of the
analytical framework, ground-state identities, modulation ODE dynamics, radial Fourier--Bessel
reduction, Fourier-domain integrating-factor formulation, and initial-data threshold analysis in:

> Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
> *The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics*,
> `arXiv:2608.15086v1` (2026).

## Formalization Notes

### 1. Transposed Prefactor and Exponent in the Intermediate Single-Bump Energy Display (Section 5.4, Line 917)

1. **Exact source location**:
   `ZK3crit-August2026.tex` (`arXiv:2608.15086v1`), Section 5.4, line 917:
   > *"We note that each individual bump has positive energy*
   > $$
   > E[0.95Q] = \tfrac12 \, 0.95^2 \|\nabla Q\|^2_{L^2} - \tfrac{10}3 0.95^{3/{10}} \|Q\|^{10/3}_{L^{10/3}} = \tfrac34 (0.95^2 - 0.95^{10/3}) M(Q) \approx 2.85,
   > $$
   > *where we used \eqref{E:Grad-Pot} and the value of the mass from \eqref{E:L2}."*

2. **Mathematical explanation of the discrepancy**:
   Under the critical energy definition `\label{EC}` (line 121),
   $$
   E[u] = \frac{1}{2} \int_{\mathbb{R}^3} \lvert \nabla u \rvert^2 \, dx - \frac{3}{10} \int_{\mathbb{R}^3} \lvert u \rvert^{10/3} \, dx,
   $$
   substituting $u = 0.95 Q$ gives the potential contribution
   $-\frac{3}{10} \, 0.95^{10/3} \|Q\|_{L^{10/3}}^{10/3}$. In the intermediate step of line 917, the
   prefactor $3/10$ and exponent $10/3$ are transposed as
   $-\frac{10}{3} \, 0.95^{3/10} \|Q\|_{L^{10/3}}^{10/3}$. Using the Pokhozhaev--Nehari identities
   `\label{E:Grad-Pot}` ($\|\nabla Q\|_{L^2}^2 = \frac{3}{2} M[Q]$ and
   $\|Q\|_{L^{10/3}}^{10/3} = \frac{5}{2} M[Q]$), the literal intermediate expression evaluates to
   $$
   \left(\frac{3}{4} \cdot 0.95^2 - \frac{25}{3} \cdot 0.95^{3/10}\right) M[Q] < 0,
   $$
   whereas the final simplified expression $\frac{3}{4}(0.95^2 - 0.95^{10/3}) M[Q] > 0$ stated at
   the end of line 917 uses the intended potential term
   $-\frac{3}{10} \, 0.95^{10/3} \|Q\|_{L^{10/3}}^{10/3}$ and is unaffected.

3. **Compiling Lean counterexample** (`Papers/arxiv_2608_15086/InitialData.lean`):
   `Papers.arxiv_2608_15086.line917_transposed_middle_term_neg_and_ne` proves on the genuine 3D
   critical ground state `groundState3D` that the literal intermediate expression
   `(1 / 2) * (19 / 20) ^ 2 * ‖∇ Q‖ ^ 2 - (10 / 3) * (19 / 20) ^ (3 / 10) * ∫ |Q| ^ (10 / 3)` is
   strictly negative (`< 0`), distinct from `zkCritEnergy3D (scaledGroundState3D (19 / 20))`, and
   distinct from `(3 / 4) * ((19 / 20) ^ 2 - (19 / 20) ^ (10 / 3)) * zkMass groundState3D`.

4. **Sharp amended theorem** (`Papers/arxiv_2608_15086/InitialData.lean`):
   `Papers.arxiv_2608_15086.zkCritEnergy3D_ninetyFivePercent_groundState3D` proves that
   `zkCritEnergy3D (scaledGroundState3D (19 / 20))` equals both
   `(1 / 2) * (19 / 20) ^ 2 * ‖∇ Q‖ ^ 2 - (3 / 10) * (19 / 20) ^ (10 / 3) * ∫ |Q| ^ (10 / 3)` and
   `(3 / 4) * ((19 / 20) ^ 2 - (19 / 20) ^ (10 / 3)) * zkMass groundState3D`, and is strictly
   positive (`> 0`).

## Source & Attribution

- **Title**: *The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics*
- **Author(s)**: Christian Klein, Svetlana Roudenko, Nikola Stoilov
- **Copyright**: Copyright © 2026 Christian Klein, Svetlana Roudenko, Nikola Stoilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15086 (`arXiv:2608.15086v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all analytical definitions, identities, asymptotic expansions,
  sharp inequalities, modulation ODE solutions, radial Fourier--Bessel reductions, Fourier
  integrating-factor equations, and initial-data mass/energy threshold formulas in Sections 1–5 of
  `ZK3crit-August2026.tex` (`arXiv:2608.15086v1`). Open Conjecture 1 (the global scattering vs.
  finite-time blow-up dichotomy for the 3D critical ZK Cauchy problem) and the GPU pseudospectral /
  RK4 numerical simulation outputs (approximate numerical values of $\theta_{2d}, \theta_{3d},
  \theta_{4d}, \|Q\|_{L^2}, Q(0)$, and fitted empirical blow-up times/exponents in Sections 2, 3,
  and 5) are outside the scope of formal proof.
- **Canonical carriers**: Built directly on `EuclideanSpace ℝ (Fin d)`, `TauCeti.W1p0` ($H^1_0(\mathbb{R}^d)$),
  `TauCeti.W1p` ($H^1(\mathbb{R}^d)$), `SchwartzMap` ($\mathcal{S}(\mathbb{R}^d, \mathbb{R})$),
  `MeasureTheory.volume`, `FourierTransform`, `Real.besselJ`, `Real.sinc`,
  `KwongUniqueProof`, `KwongEllipticReg`, `PohozaevVirial`, `YukawaAsymptotics`, and
  `WeinsteinGagliardoNirenberg`.

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `Papers/arxiv_2608_15086.lean` | Umbrella module re-exporting all five formalization modules. |
| `Papers/arxiv_2608_15086/GroundState.lean` | Mass and energy functionals ($M[u], E_p[u], E[u]$), $L^2$-critical scaling invariance, centered positive radial ground states (`critGroundState`, `groundState3D`, `groundState3DPow`), refined 3D Yukawa expansion and truncated-domain Robin boundary decay, Pokhozhaev--Nehari identities, Weinstein's sharp 3D Gagliardo--Nirenberg inequality, and subcritical/supercritical energy coercivity. |
| `Papers/arxiv_2608_15086/EllipticDecay.lean` | Global $C^\infty$ bootstrap for positive classical solutions of $-\Delta Q + Q = Q^p$, all-order radial ratio bounds and exponential decay of iterated Fréchet derivatives, Schwartz promotion (`schwartzOfExpDecay`), and linearized operator identities on $\Lambda_d Q$ and $\partial_v Q$. |
| `Papers/arxiv_2608_15086/ModulationODE.lean` | General-dimension critical exponents $p = 1 + 4/d$ and homogeneous nonlinearities ($d = 2, 3, 4$), scaling generator skew-adjointness, near-soliton rescaled ZK PDE identities, explicit modulation ODE integration ($b_s + \theta b^2 = 0$, $\lambda_s/\lambda = -b$, $ds/dt = \lambda^{-3}$), and $(T-t)^{-\beta}$ blow-up rate laws. |
| `Papers/arxiv_2608_15086/RadialFourier.lean` | Unitary $(2\pi)^{-d/2}$ Fourier calculus and Plancherel identities, transverse Schwartz Helmholtz corrector $(-\Delta_z + 1)h = \Delta_z F$, Fourier-domain 3D ZK equation and integrating-factor ODE, coordinate projection-slice theorem, spherical character integrals ($\mathrm{sinc}$ in 3D, $J_{\nu}$ in general $d$), Grafakos--Teschl radial Fourier--Bessel transform, and polar $L^2$ quotient reductions ($d = 2, 3, 4$). |
| `Papers/arxiv_2608_15086/InitialData.lean` | Perturbed ground states $u_0 = A Q$, single Gaussians $u_0(X) = A e^{-\alpha\|X\|^2}$ with mass and energy thresholds $A_M(\alpha) < A_E(\alpha)$ and $5.93 < A_E(1) < 5.95$, $z$-separated double Gaussians ($M[u_0] > M[Q]$, single-bump $E > 0$), and $y$-separated double solitons ($M[u_0] > 1.8 M[Q]$, repaired $E[0.95 Q]$ identity, and Section 5.4 line 917 formalization note witness). |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2608_15086`.

| Source item (`ZK3crit-August2026.tex`, `arXiv:2608.15086v1`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1, `\label{ZK}` (lines 103–108): 3D critical ZK equation $u_t + (\Delta u + \lvert u \rvert^{4/3} u)_x = 0$ and $u^{7/3}$ | `ModulationODE.lean` | `critNonlinearity3D`, `critNonlinearity3D_eq_rpow_of_nonneg`, `zkSpatialOp` |
| Section 1, `\label{dilation}` (lines 118–135, 161–163): mass $M[u]$, energy $E[u]$, and $L^2$-critical scaling invariance | `GroundState.lean` | `zkMass`, `zkMass_eq_integral_sq`, `zkMass_fiberDilateUniv`, `zkEnergyPow`, `zkCritEnergy3D`, `zkCritEnergy3D_eq`, `zkCritEnergy3D_fiberDilateUniv` |
| Section 1, `\label{L1-inv}` (line 126): first-axis integral projection $F(y_2, y_3) = \int_{\mathbb{R}} u(y_1, y_2, y_3)\,dy_1$ | `RadialFourier.lean` | `projFirstSchwartz`, `projFirstSchwartz_apply` |
| Section 1, `\label{prop-Q}` (lines 165–172): positive radial ground state $-Q + \Delta Q + Q^{7/3} = 0$, $C^\infty$ smoothness, monotone radial decay, and all-order exponential decay | `GroundState.lean`, `EllipticDecay.lean` | `groundState3D`, `groundState3DRad`, `groundState3DFun`, `groundState3DFun_pde`, `groundState3DRad_ode`, `contDiff_infty_of_pos_semilinearElliptic`, `exists_iteratedFDeriv_exp_decay_of_pos_radial_yukawa`, `schwartzOfExpDecay` |
| Sections 2.2–2.3, `\label{E:3D-rate}` (lines 244–374): near-soliton decomposition, modulation ODE system, $\beta = 1/(3-\theta)$, 2D window $\beta \in (5/7, 5/6)$, and 3D $L^2$-gradient / $L^\infty$ blow-up rates | `ModulationODE.lean` | `localizedProfile`, `nearSolitonDecomp`, `nearSolitonDecomp_two`, `nearSolitonDecomp_three`, `blowUpRateExp`, `blowUpRateExp_mem_twoDim_window_iff`, `modParamB`, `modParamLam`, `physModRescaledTime`, `physModLam`, `physModLam_eq_rpow`, `sqrt_integral_norm_gradient_physModLam_sq`, `sSup_range_norm_physModLam`, `sSup_range_norm_physModLam_three` |
| Sections 2.3–2.4 & 2.6, `\label{E:theta-4d}` (lines 325–419, 570–606): Fourier projection-slice theorem, spherical character integrals ($\mathrm{sinc}$ in 3D, $J_{\nu}$ in general $d$), Grafakos--Teschl radial Fourier transform, and polar $L^2$ rate-quotient reduction | `RadialFourier.lean` | `consVec`, `tailVec`, `consVecLIE`, `projFirstSchwartz`, `unitaryFourierReal_projFirstSchwartz`, `integral_sphere_three_exp_inner_eq_sinc`, `integral_sphere_exp_inner_eq_besselJ`, `radialFourierKernel`, `radialFourierKernel_two`, `radialFourierKernel_three`, `radialFourierKernel_four_of_ne_zero`, `unitaryFourierReal_radial_eq_kernel`, `unitaryFourierReal_radial_eq_besselJ`, `radialQuotient_eq_polar`, `radialQuotient_eq_polar_one`, `radialQuotient_eq_polar_two`, `radialQuotient_eq_polar_three` |
| Section 2.5, `\label{E:beta-d}` (lines 432–562): general dimension $p = 1 + 4/d$, rescaled ZK PDE, linearized identity $L_d \Lambda_d Q_d = -2 Q_d$, Helmholtz corrector $(-\Delta_z + 1)h_d = \Delta_z F_d$, Plancherel pairing $\int (F + h) F = \int \lvert \widehat{F} \rvert^2 / (1 + \lvert \xi \rvert^2)$, and $\theta \in (0, 2) \implies \beta_d \in (1/3, 1)$ | `ModulationODE.lean`, `EllipticDecay.lean`, `RadialFourier.lean` | `critExp`, `critNonlinearity`, `IsCritHomogeneous`, `scalingGen`, `integral_scalingGen_mul_eq_neg`, `rescaledZKField`, `rescaledZKField_pde_identity`, `rescaledZKField_pde_identity_unitSpeed`, `linearizedScaling_critExp_eq_neg_two`, `linearizedDirectionalDeriv_eq_zero`, `helmholtzInvSchwartz`, `helmholtzCorrectorSchwartz`, `neg_laplacian_helmholtzCorrectorSchwartz_add_self`, `unitaryFourierReal_helmholtzCorrectorSchwartz`, `integral_add_helmholtzCorrectorSchwartz_mul_self`, `blowUpRateExp_mem_Ioo_of_mem_Ioo` |
| Section 3, `\label{E:Qgen}` (lines 621–636): 3D ground state $-Q + \Delta Q + Q^p = 0$ ($1 < p < 5$), radial ODE, refined Yukawa asymptotics $Q(r) = c \frac{e^{-r}}{r}(1 + O(1/r))$, and truncated-domain Robin boundary decay $Q'(R) + (1 + 1/R)Q(R) = O(R^{-2} Q(R))$ | `GroundState.lean` | `groundState3DPow`, `groundState3DPowRad`, `groundState3DPowFun`, `groundState3DPowFun_pde`, `groundState3DPowRad_ode`, `exists_groundState3DPowRad_yukawa_isBigO`, `deriv_groundState3DPowRad_robin_isBigO`, `tendsto_groundState3DPowRad_robin_div`, `exists_groundState3DRad_yukawa_isBigO`, `deriv_groundState3DRad_robin_isBigO` |
| Section 3, `\label{E:Grad-Pot}` (lines 639–659): Nehari and Pokhozhaev identities, $E_p[Q] = \frac{3p-7}{2(5-p)} M[Q]$, $E[Q] = 0$, $\lVert \nabla Q \rVert_{L^2}^2 = \frac{3}{2} M[Q]$, and $\lVert Q \rVert_{L^{10/3}}^{10/3} = \frac{5}{2} M[Q]$ | `GroundState.lean` | `groundState3DPow_nehari`, `groundState3DPow_pokhozhaev`, `groundState3DPow_norm_gradient_sq`, `groundState3DPow_integral_rpow`, `zkEnergyPow_groundState3DPow`, `zkCritEnergy3D_groundState3D`, `groundState3D_norm_gradient_sq`, `groundState3D_integral_rpow` |
| Section 3, Section 1 (line 203): sharp 3D Gagliardo--Nirenberg inequality with $C_{\mathrm{GN}} = \frac{5}{3} M[Q]^{-2/3}$, energy coercivity, and $E[u] < 0 \implies M[u] > M[Q]$ | `GroundState.lean` | `sharpGNConst3D`, `sharpGNConst3D_eq_norm_rpow`, `gagliardoNirenberg_3d`, `gagliardoNirenberg_3d_eq_groundState`, `zkCritEnergy3D_ge_coercive`, `zkMass_gt_groundState3D_of_zkCritEnergy3D_neg`, `norm_gradient_sq_le_of_zkMass_lt` |
| Section 4, `\label{ZKIF}` (lines 717–742): unitary Fourier transform, Fourier-domain 3D ZK equation, signed nonlinearity $\lvert u \rvert^{7/3} \mathrm{sign}(u)$, and integrating-factor ODE | `ModulationODE.lean`, `RadialFourier.lean` | `critNonlinearity3D_eq_abs_rpow_mul_sign`, `unitaryFourier`, `unitaryFourierReal`, `unitaryFourierReal_zkSpatialOp3D`, `hasDerivAt_unitaryFourierReal_zk3D`, `deriv_unitaryFourierReal_zk3D`, `hasDerivAt_zkIntegratingFactor3D`, `deriv_zkIntegratingFactor3D`, `hasDerivAt_zkIntegratingFactor3D_travelingSoliton`, `hasDerivAt_zkIntegratingFactor3D_zero` |
| Section 5.1 (lines 760–773): perturbed ground-state initial data $u_0 = A Q$ and subcritical/supercritical regimes ($A = 1.1$) | `InitialData.lean` | `scaledGroundState3D`, `zkMass_scaledGroundState3D`, `zkCritEnergy3D_scaledGroundState3D`, `zkMass_lt_and_zkCritEnergy3D_pos_scaledGroundState3D`, `zkMass_gt_and_zkCritEnergy3D_neg_scaledGroundState3D_eleven_tenths` |
| Section 5.2, `\label{E:Gaussian-energy-threshold}` (lines 796–831): Gaussian initial data $u_0(X) = A e^{-\alpha \|X\|^2}$, mass threshold $A_M(\alpha)$, energy formula and threshold $A_E(\alpha) = \frac{5}{9} 15^{7/8} \alpha^{3/4}$, $A_M(\alpha) < A_E(\alpha)$, $5.93 < A_E(1) < 5.95$, and $A = 6.5$ | `InitialData.lean` | `gaussian3DFun`, `gaussian3D`, `zkMass_gaussian3D`, `gaussianMassThreshold`, `zkMass_gaussian3D_lt_iff`, `zkCritEnergy3D_gaussian3D`, `gaussianEnergyThreshold`, `zkCritEnergy3D_gaussian3D_eq_zero_iff`, `zkCritEnergy3D_gaussian3D_neg_iff`, `gaussianMassThreshold_lt_gaussianEnergyThreshold`, `gaussianEnergyThreshold_one_bounds`, `zkMass_gt_and_zkCritEnergy3D_neg_gaussian3D_six_point_five` |
| Section 5.3, `\label{E:doubleG-mass}` (lines 853–872): double-Gaussian initial data, exact overlap mass $M[u_0] = 50(\pi/2)^{3/2}(1 + e^{-\pi^2/2}) > M[Q]$, and positive single-bump energy at $A = 5$ | `InitialData.lean` | `doubleGaussian3D`, `paperDoubleGaussian3D`, `zkMass_doubleGaussian3D`, `zkMass_paperDoubleGaussian3D`, `zkMass_groundState3D_lt_paperDoubleGaussian3D`, `zkCritEnergy3D_gaussian3D_five_pos` |
| Section 5.4, `\label{E:doubleQ}` (lines 904–922): double-soliton initial data $u_0 = 0.95 Q(x, y - \pi/2, z) + 0.95 Q(x, y + \pi/2, z)$, overlap mass $M[u_0] > 1.8 M[Q]$, and repaired single-bump energy $E[0.95 Q] = \frac{3}{4}(0.95^2 - 0.95^{10/3}) M[Q] > 0$ (see `## Formalization Notes` for line 917) | `InitialData.lean` | `doubleSoliton3D`, `zkMass_doubleSoliton3D_component`, `zkMass_doubleSoliton3D_gt_threeSixtyOne_twoHundredths`, `zkMass_doubleSoliton3D_gt`, `zkCritEnergy3D_ninetyFivePercent_groundState3D`, `line917_transposed_middle_term_neg_and_ne` |
