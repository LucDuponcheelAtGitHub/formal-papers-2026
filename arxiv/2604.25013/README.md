# The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian Solutions (`arXiv:2604.25013v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Singular Behaviour of Ambipolar Diffusion Revealed by 1D Cartesian Solutions*
- **Author(s)**: F. Moreno-Insertis, E. R. Priest, D. Nóbrega-Siverio
- **Copyright**: Copyright © 2026 F. Moreno-Insertis, E. R. Priest, D. Nóbrega-Siverio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25013 (`arXiv:2604.25013v1`); DOI: https://doi.org/10.1051/0004-6361/202659489; arXiv astro-ph.SR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, and proofs in `Papers.arxiv_2604_25013` are verified in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero custom megatheorems.

- **Analytical scope formalized**: Every analytical derivation and mathematical theorem in Sections 1, 2, 3, and 6.2 of `ambipolar_diffusion_accepted.tex` (`arXiv:2604.25013v1`), together with the analytical lobe magnetic flux scaling law in Section 5.1 (lines 1548–1556), is formalized on canonical shared `Mathlib` and `PaperLib` carriers (`IncompressibleNavierStokes.Vec3`, `TauCeti.PDE.crossProduct3D`, `Real.signedCbrt`, `Real.dawson`, `PorousMedium.zkbProfile`, `TauCeti.PDE.barenblattProfile`, `intervalIntegral.hasDerivAt_integral_of_continuousOn`, and `HasDerivAt`).
- **Source adjustments logged in [Formalization Notes](#formalization-notes)**: Two minor algebraic sign/factor slips in the compiled source text — Eq. (35) (`\label{eq:K_def}`, line 823) and the antisymmetric amplitude normalization formula in Section 3.4.1 (line 1103) — are refuted by explicit counterexamples and proved in repaired form (`Papers.arxiv_2604_25013.tauSelfSimilar_solves_separationODE`, `separationODE_unique`, `antisymmetric_amplitude_eq`).
- **Notes on mathematical conventions and prose approximations**:
  - In Section 2.1.1 (line 518), the text informally summarizes the Joule dissipation ratio on $[-l_d, l_d]$ versus $[0, L_0]$ as "a factor $q$"; `parker_joule_dissipation_ratio` proves the exact factor $(2/\sqrt{3}) q \approx 1.155\, q$.
  - In Section 2.2 (Eq. 29 / Fig. 3), dimensionless stagnation-point solutions with $\tilde{B}(0) = 0$ stay strictly positive for $\tilde{x} > 0$, rise below the ideal hyperbola $1/\tilde{x}$ up to a unique peak on $\tilde{B} = 1/\tilde{x}$, and cross above $1/\tilde{x}$ to decrease monotonically toward it (`stagnationDimless_hyperbola_crossing`); `dawsonField` provides the purely Ohmic ($r_a = 0$) global witness via `Real.dawson`.
  - In Section 3.1 (Eq. 31, lines 762–768), the dipole formula writes $x^{4/3}$ and $x^{1/3}$ across both signs of $x$; `dipoleField` formalizes the exact antisymmetric real extension via $|x|^{4/3}$ and `Real.signedCbrt`.
  - Sections 4 and 5 report empirical numerical PDE time integrations and 3D Bifrost code benchmarks, and Tables 1 and 2 list numerical shooting/phase-plane parameters for higher self-similar harmonics ($n \ge 1$ symmetric, $n \ge 2$ antisymmetric, referencing Hulshof 1991 and Bernis–Hulshof–Vázquez 1993) without closed-form proofs; those numerical runs and tables lie outside the analytical proof scope (aside from Table 1 row 0, Table 2 row 1, and the analytical lobe-flux exponent in Section 5.1, which are formalized in full).

## Module Map

| Module | Source Coverage (`ambipolar_diffusion_accepted.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2604_25013/Defs.lean) | Secs. 1, 2, 2.2, 6.2: Eqs. (2), (4)–(5), (7)–(9), (11)–(12), (15), (23), (49) | `ambipolarCoeff`, `ohmicTimescale`, `ambipolarTimescale`, `advectiveTimescale`, `parkerRatioSq`, `ionDrift_from_neutralSlip`, `driftSpeed1D`, `diffusiveFlux`, `stationaryFlux`, `IsAmbipolarOhmicSol`, `planarField3D`, `induction_3D_to_1D` |
| [`ConservationAndParker.lean`](Papers/arxiv_2604_25013/ConservationAndParker.lean) | Sec. 2 & Sec. 2.1: Eq. (13), Fig. 1, Eqs. (14)–(19), Fig. 2 | `fluxIntegral_hasDerivAt`, `stationaryFlux_const_of_hasDerivAt_zero`, `steadyPureAmbipolar`, `parkerCubic`, `parkerField`, `parkerAmbipolar`, `parkerLinear`, `parkerDiffusiveLength`, `parker_flux_transfer_rate_eq`, `parker_joule_dissipation_ratio` |
| [`StagnationFlow.lean`](Papers/arxiv_2604_25013/StagnationFlow.lean) | Sec. 2.2: Eqs. (20)–(29), Fig. 3 | `stagnationVelocity`, `spatialDiv_stagnationVelocity`, `IsStagnationODE`, `crossProduct3D_stagnationVelocity_planarField3D`, `steadyOhmsLaw_3D_iff_1D`, `stagnation_uniform_flux_transfer`, `IsStagnationDimlessODE`, `isStagnationODE_iff_isStagnationDimlessODE`, `stagnationIdeal`, `stagnationAmbipolar`, `stagnationOhmic`, `stagnationLengthLa`, `stagnationLengthLd`, `stagnationDimless_hyperbola_crossing`, `dawsonField`, `dawsonField_eq_exp_integral`, `exists_stagnationDimlessSolution` |
| [`SelfSimilar.lean`](Papers/arxiv_2604_25013/SelfSimilar.lean) | Secs. 3.2, 3.3, 3.4, 5.1: Eqs. (32)–(45), lines 787–1110, 1548–1556 | `selfSimilarField`, `selfSimilarFluxProfile`, `selfSimilar_pde_iff`, `tauSelfSimilar`, `alphaExponent`, `gammaExponent`, `tauSelfSimilar_solves_separationODE`, `separationODE_literal_counterexample`, `separationODE_unique`, `SatisfiesSelfSimilarODE`, `SatisfiesPiecewiseSelfSimilarODE`, `SatisfiesStretchedODE`, `symmetric_ode_integral_eq`, `symmetric_ode_zero_flux_edge`, `symmetric_ode_zero_edge_flux_eq`, `selfSimilar_lobeFlux_eq`, `internalNull_cube_div_tendsto`, `outerFront_sq_div_tendsto`, `antisymmetric_amplitude_eq`, `antisymmetric_amplitude_literal_counterexample` |
| [`Eigenmodes.lean`](Papers/arxiv_2604_25013/Eigenmodes.lean) | Secs. 3.1, 3.3, 3.4: Eqs. (30)–(31), (45)–(48), Table 1 row 0, Table 2 row 1 | `symmetricMode0`, `symmetricMode0_satisfiesPiecewiseSelfSimilarODE`, `zkbpScale`, `zkbpField`, `zkbConstD_two`, `zkbpField_eq_zkbProfile`, `zkbpField_eq_barenblattProfile`, `zkbpField_isAmbipolarOhmicSol`, `zkbpField_totalFlux_eq`, `antisymmetricFamily`, `antisymmetricMode1`, `dipoleEndpoint`, `dipoleH`, `dipoleK`, `dipoleScale`, `dipoleField`, `dipoleField_isAmbipolarOhmicSol`, `dipoleField_tendsto_centralFlux`, `dipoleField_tendsto_outerFlux`, `dipoleField_totalFlux_eq_zero` |
| Root [`../arxiv-2604.25013.lean`](Papers/arxiv_2604_25013/) | Umbrella export | Re-exports all five modules above |

## Formalization Notes

### Source Notes & Adjustments (`arXiv:2604.25013v1`)

All items below concern typographical or algebraic sign/factor discrepancies in the compiled source text `ambipolar_diffusion_accepted.tex` (`arXiv:2604.25013v1`). Each entry provides a verified counterexample and sharp repair theorem in Lean 4 under standard Lean axioms.

### 1. Temporal Separation ODE Sign in Eq. (35)

- **Source location**: `ambipolar_diffusion_accepted.tex:823` (`\label{eq:K_def}`, Section 3.2, `arXiv:2604.25013v1`).
- **Source statement**: Writes
  $$-\left(\frac{\mathcal{L}}{\mathcal{B}}\right)^2 \frac{\dot{\mathcal{B}}}{\mathcal{B}} = -K, \qquad \left(\frac{\mathcal{L}}{\mathcal{B}}\right)^2 \frac{\dot{\mathcal{L}}}{\mathcal{L}} = H.$$
- **Discrepancy**: Substituting Eq. (32) ($\mathcal{B}(t)f(x/\mathcal{L}(t))$) into the 1D purely ambipolar induction equation produces Eq. (33):
  $$0 = -\left(\frac{\mathcal{L}}{\mathcal{B}}\right)^2 \frac{\dot{\mathcal{B}}}{\mathcal{B}}\, f + \left(\frac{\mathcal{L}}{\mathcal{B}}\right)^2 \frac{\dot{\mathcal{L}}}{\mathcal{L}}\, \xi f' + \chi_a (f^2 f')'.$$
  Comparing the coefficient of $f$ with Eq. (39) (`\label{eq:selfsimilar_0}`, $0 = K f + H \xi f' + (f^2 f')'$) and evaluating Eqs. (36)–(38) ($\mathcal{B} = \tau_s^\alpha$, $\mathcal{L} = \tau_s^\gamma$, $\tau_s = 1 + 2(H+K)(t - t_{00})$, $\alpha = -K/(2K+2H)$, $\gamma = H/(2K+2H)$) gives
  $$-\left(\frac{\mathcal{L}}{\mathcal{B}}\right)^2 \frac{\dot{\mathcal{B}}}{\mathcal{B}} = -\tau_s \left(\frac{-K}{\tau_s}\right) = +K$$
  rather than $-K$.
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2604_25013.separationODE_literal_counterexample` (`SelfSimilar.lean`) exhibits $H = 1$, $K = 1$, $t_{00} = 0$, $t = 0$ where the power-law solution satisfies $-(\mathcal{L}/\mathcal{B})^2 (\dot{\mathcal{B}}/\mathcal{B}) = 1 \neq -K$.
  - Repair and uniqueness: `Papers.arxiv_2604_25013.tauSelfSimilar_solves_separationODE` and `Papers.arxiv_2604_25013.separationODE_unique` (`SelfSimilar.lean`).

### 2. Antisymmetric Amplitude Normalization Factor $\chi_a$

- **Source location**: `ambipolar_diffusion_accepted.tex:1102-1104` (`\label{sec:antisymmetric_eqs}`, Section 3.4.1, `arXiv:2604.25013v1`).
- **Source statement**: Writes
  $$\mathcal{B}(t) = \left[-(F_d)_0(t)\, \chi_a\, \mathcal{L}(t) / H^{1/2}\right]^{1/3}.$$
- **Discrepancy**: Combining Eq. (12) ($F_d = -\chi_a B^2 \partial_x B$ for $\eta = 0$), Eq. (34), and the stretched coordinate $\hat{\xi} = H^{1/2}\xi = H^{1/2} x / \mathcal{L}(t)$ yields
  $$F_d(x, t) = -\chi_a \frac{\mathcal{B}(t)^3 H^{1/2}}{\mathcal{L}(t)} f(\hat{\xi})^2 \frac{df}{d\hat{\xi}}(\hat{\xi}).$$
  Taking $x \to 0^+$ under the boundary condition $f^2\, df/d\hat{\xi} \to 1$ gives $(F_d)_0(t) = -\chi_a \mathcal{B}(t)^3 H^{1/2} / \mathcal{L}(t)$, so solving for $\mathcal{B}(t)$ places $\chi_a$ in the denominator:
  $$\mathcal{B}(t) = \left[\frac{-(F_d)_0(t)\, \mathcal{L}(t)}{\chi_a\, H^{1/2}}\right]^{1/3}.$$
- **Lean formalization**:
  - Counterexample: `Papers.arxiv_2604_25013.antisymmetric_amplitude_literal_counterexample` (`SelfSimilar.lean`) exhibits $\chi_a = 2$, $B_{00} = 1$, $L_{00} = 1$, $H = 2\sqrt{6}/3$, and $\hat{f}(y) = (3y)^{1/3}$ where the literal formula evaluates to $4^{1/3} \neq 1 = B_{00}$.
  - Repair: `Papers.arxiv_2604_25013.antisymmetric_amplitude_eq` (`SelfSimilar.lean`).
