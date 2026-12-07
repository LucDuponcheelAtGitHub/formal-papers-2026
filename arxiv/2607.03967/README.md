# Second-Moment Method for Transport Problems with Anisotropic Scattering

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of India J. Allan and Dmitriy Y. Anistratov, *"Second-Moment Method for Transport Problems with Anisotropic Scattering"* (`arXiv:2607.03967v2`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2607_03967`.

## Formalization Notes

The notes below record four mathematical statement discrepancies identified while formalizing India J. Allan and Dmitriy Y. Anistratov, *"Second-Moment Method for Transport Problems with Anisotropic Scattering"* (`arXiv:2607.03967v2`, source file `allan-anistratov-SM-method-for-BTE-with-anisotropic-_scattering-arXiv-2026-v2.tex`), together with compiling counterexamples on genuine mathematical carriers in [Errata.lean](Papers/arxiv_2607_03967/Errata.lean) and the corresponding amended definitions and theorems across the formalization.

### Verified Statement Discrepancies

#### 1. Factor-of-$2\pi$ Normalization Mismatch in Continuous and Discrete Scattering Operators

- **Source Location (`arXiv:2607.03967v2`)**:
  - Section 2, Eq. (1) (lines 97–102): continuous Boltzmann transport equation.
  - Section 2, Eq. (13) (lines 182–188): continuous closed high-order transport equation.
  - Section 3, Eq. (16) (lines 233–243): discrete LLD high-order transport equation.
- **Note**:
  In Section 2 (lines 121–122 and 139–140), the angular moments and phase-function Legendre coefficients carry the $2\pi$ azimuthal normalization
  $$\phi(x) = 2\pi \int_{-1}^1 \psi(x, \mu)\,d\mu, \quad J(x) = 2\pi \int_{-1}^1 \mu \psi(x, \mu)\,d\mu, \quad f_{s,\ell} = 2\pi \int_{-1}^1 f_s(\mu_0) P_\ell(\mu_0)\,d\mu_0,$$
  so that a normalized isotropic phase function is $f_s(\mu_0) = \frac{1}{4\pi}$ ($f_{s,0} = 1$), and the isotropic source enters Eqs. (1), (13), and (16) as $\frac{1}{4\pi} q(x)$, whose $2\pi$-polar integral is $2\pi \int_{-1}^1 \frac{1}{4\pi} q(x)\,d\mu = q(x)$, matching the LOSM balance equation Eq. (4a). However:
  1. In Eq. (1), the scattering term is written with an extra $\frac{1}{4\pi}$ factor in front of $\int_0^{2\pi} d\gamma' \int_{-1}^1 d\mu'\, f_s(\mu_0)\psi(x, \mu')$. Because $2\pi \int_{-1}^1 f_s(\mu_0)\,d\mu_0 = f_{s,0}$, integrating Eq. (1) over $2\pi \int_{-1}^1 (\cdot)\,d\mu$ produces $\frac{1}{4\pi}\sigma_{s,0}(x)\phi(x) + q(x)$ instead of $\sigma_{s,0}(x)\phi(x) + q(x)$.
  2. Conversely, in the prolonged high-order equations Eq. (13) and Eq. (16), the scattering prefactors are written as $\frac{1}{2}\sigma_s(x)$ and $\frac{3}{2}\sigma_s(x)$ (respectively $\frac{\Delta x_i}{2}\sigma_{s,i}$) multiplying $2\pi$-normalized moments $\phi(x)$ and $J(x)$. Applying $2\pi \int_{-1}^1 (\cdot)\,d\mu$ to Eq. (13) produces $2\pi \sigma_{s,0}(x)\phi(x) + q(x)$ instead of $\sigma_{s,0}(x)\phi(x) + q(x)$, and Eq. (1) and Eq. (13) differ in their scattering terms by $8\pi^2$ when substituting the phase expansion Eq. (8).
- **Counterexample (`Errata.lean`)**:
  `Papers.arxiv_2607_03967.erratum_continuous_two_pi_discrepancy` (comparing `paperUnadjustedContinuousBTE` and `paperUnadjustedProlongedRHS` against `HoldsContinuousBTE`, `HoldsContinuousHighOrder`, and `HoldsContinuousLOSM`) constructs an explicit uniform isotropic slab problem ($X = 1$, $\sigma_t = 1$, $\sigma_s = 1/2$, $f_s(\mu_0) = \frac{1}{4\pi}$ with $f_{s,0} = 1$, $q = 2\pi$, $\psi(x, \mu) = 1$, $\phi(x) = 4\pi \ne 0$, $J(x) = 0$) that simultaneously solves the consistent continuous BTE, high-order NSM, and LOSM systems, yet fails `paperUnadjustedContinuousBTE` ($1 \ne \frac{1}{8\pi} + \frac{1}{2}$) and `paperUnadjustedProlongedRHS` ($1 \ne \pi + \frac{1}{2}$).
- **Formalized statement**:
  Using the azimuthal integral `azimuthalAvg fs μ' μ` $= \int_0^{2\pi} f_s(\mu_0)\,d\gamma'$, the direct scattering operator is $\sigma_s(x) \int_{-1}^1 f_s(\mu', \mu)\psi(x, \mu')\,d\mu'$ (`directScatteringRHS`) and the prolonged scattering operator carries the matching $\frac{1}{4\pi}$ and $\frac{3}{4\pi}$ prefactors (`prolongedScatteringRHS` in [ContinuousNSM.lean](Papers/arxiv_2607_03967/ContinuousNSM.lean); `discreteProlongedRHS` and `discreteBTERHS` in [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)), yielding exact operator equivalence (`prolongedScatteringRHS_eq_directScatteringRHS`) and moment conservation (`moment0_prolongedScatteringRHS`, `moment1_prolongedScatteringRHS`).

---

#### 2. Extraneous Cell-Width Factor $\Delta x_i$ in the Discrete LLD Streaming Term

- **Source Location (`arXiv:2607.03967v2`)**:
  Section 3, Eq. (16) (lines 233–236):
  $$\mu_m \Delta x_i \Big( \mathbb{L}^b \boldsymbol{\psi}_{m,i}^b + \mathbb{L} \boldsymbol{\psi}_{m,i} \Big) + \Delta x_i \sigma_{t,i} \Big) \mathbb{M} \boldsymbol{\psi}_{m,i} = \dots$$
- **Note**:
  Integrating the streaming term $\int_{x_i}^{x_{i+1}} b_{\alpha,i}(x) \mu_m \frac{\partial \psi_{m,i}}{\partial x}\,dx$ by parts against the linear-discontinuous basis functions $b_{L,i}(x) = (x_{i+1} - x)/\Delta x_i$ and $b_{R,i}(x) = (x - x_i)/\Delta x_i$ yields the boundary trace $\mu_m \mathbb{L}^b \boldsymbol{\psi}_{m,i}^b$ and the interior volume term $-\int_{x_i}^{x_{i+1}} \frac{db_{\alpha,i}}{dx} \mu_m \psi_{m,i}\,dx = \mu_m \mathbb{L} \boldsymbol{\psi}_{m,i}$, because $\frac{db_{L,i}}{dx} = -\frac{1}{\Delta x_i}$ and $\frac{db_{R,i}}{dx} = +\frac{1}{\Delta x_i}$ already cancel the interval length $\Delta x_i$ (`variational_streaming_eq_lld` in [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)). In contrast, the collision, scattering, and source terms are integrated against undifferentiated basis functions and therefore carry one factor of $\Delta x_i$. Multiplying the streaming term by an additional $\Delta x_i$ makes the streaming term scale as $O(\Delta x_i)$ relative to the volume terms, prevents interior interface fluxes from telescoping with cell balances, and violates algebraic moment consistency with the discrete LOSM system whenever $\Delta x_i \ne 1$.
- **Counterexample (`Errata.lean`)**:
  `Papers.arxiv_2607_03967.erratum_lld_streaming_dx_discrepancy` (testing `paperUnadjustedDiscreteLLD`) constructs a 2-cell uniform mesh on $[0, 1]$ (`uniformTwoCellMesh`, $\Delta x_0 = \Delta x_1 = 1/2$) with $S_2$ Gauss–Legendre quadrature (`s2Quadrature`), $\sigma_{t,i} = \sigma_{s,i} = 1$, normalized linear-anisotropic phase function $f_s(\mu_0) = \frac{1}{4\pi}(1 + \mu_0)$, $q = 0$, and strictly positive linear angular flux $\psi_{m,i,\alpha} = 2 + x_{i,\alpha} - \frac{3}{2}\mu_m > 0$. This state satisfies both `HoldsDiscreteBTELLD` and `HoldsDiscreteLOSMLLD`, whereas `paperUnadjustedDiscreteLLD` fails with residual $\frac{1}{8\sqrt{3}} \ne 0$.
- **Formalized statement**:
  Omitting the extraneous $\Delta x_i$ from the streaming term (`HoldsDiscreteHighOrderLLD` and `HoldsDiscreteBTELLD` in [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)) restores variational integration-by-parts consistency (`variational_streaming_eq_lld`), discrete LOSM moment consistency (`discreteHighOrderLLD_moments_eq_discreteLOSMLLD`), telescoping global conservation (`discreteLOSM_global_conservation`), and full discrete equivalence (`discreteNSM_iff_discreteBTE`).

---

#### 3. Missing $2\pi$ Factor in the Initial Incoming Boundary Scalar Flux $\phi_{in}^{\pm}$

- **Source Location (`arXiv:2607.03967v2`)**:
  Section 2, line 194 and Algorithm 1 (line 198):
  $$\phi_{in}^{\pm} = \pm \int_0^{\pm 1} \psi_{in}^{\pm}\,d\mu, \qquad B_0^{(0)} = \frac{1}{2}\phi_{in}^+ - J_{in}^+, \quad B_X^{(0)} = J_{in}^- + \frac{1}{2}\phi_{in}^-.$$
- **Note**:
  Because the slab scalar flux $\phi = 2\pi \int_{-1}^1 \psi\,d\mu$, incoming currents $J_{in}^{\pm} = \pm 2\pi \int_0^{\pm 1} \mu \psi_{in}^{\pm}\,d\mu$, and boundary closures $B_0 = 2\pi \int_{-1}^1 (\frac{1}{2} - |\mu|)\psi(0, \mu)\,d\mu$ and $B_X = 2\pi \int_{-1}^1 (\frac{1}{2} - |\mu|)\psi(X, \mu)\,d\mu$ all include the $2\pi$ azimuthal factor, evaluating $B_0$ and $B_X$ when outgoing boundary fluxes vanish ($\psi(0, \mu) = 0$ for $\mu < 0$, or $\psi(X, \mu) = 0$ for $\mu > 0$) gives
  $$B_0 = \frac{1}{2}\left(2\pi \int_0^1 \psi_{in}^+(\mu)\,d\mu\right) - J_{in}^+, \qquad B_X = J_{in}^- + \frac{1}{2}\left(2\pi \int_{-1}^0 \psi_{in}^-(\mu)\,d\mu\right).$$
  Thus $\phi_{in}^{\pm}$ must be defined as $\phi_{in}^{\pm} = \pm 2\pi \int_0^{\pm 1} \psi_{in}^{\pm}\,d\mu$ (`inflowFluxPos` and `inflowFluxNeg` in [ContinuousNSM.lean](Papers/arxiv_2607_03967/ContinuousNSM.lean)) so that $B_0^{(0)}$ and $B_X^{(0)}$ agree with $B_0$ and $B_X$ on pure-inflow states (`boundaryClosureB0_eq_inflow_sub_current`, `boundaryClosureBX_eq_current_add_inflow`).
- **Counterexample (`Errata.lean`)**:
  `Papers.arxiv_2607_03967.erratum_inflow_flux_two_pi_discrepancy` evaluates the unit constant angular flux $\psi(x, \mu) = 1$ with $\psi_{in}^+(\mu) = 1$: both the exact boundary closure `boundaryClosureB0 ψ` and the $2\pi$-consistent initialization `nsmInitB0 ψInPos` equal $0$, whereas omitting $2\pi$ in `paperUnadjustedInitB0 ψInPos` yields $\frac{1}{2} - \pi \ne 0$.

---

#### 4. Angular Quadrature Residual-Annihilation Hypothesis for Discrete Moment Consistency

- **Source Location (`arXiv:2607.03967v2`)**:
  Section 3, lines 220 and 295–297: algebraic consistency between the discrete high-order LLD transport equation Eq. (16) and the discrete LOSM LLD equations for a general discrete-ordinates quadrature set $\{\mu_m, w_m\}_{m=1}^{n_\mu}$.
- **Note**:
  In the continuous setting, taking the $0$-th and $1$-st polar moments of the prolonged scattering operator annihilates the truncated $P_2$ residual factor $F_s^*(x, \mu)$ identically for any continuous phase function $f_s$ because $P_0(\mu_0)$ and $P_1(\mu_0)$ are orthogonal to $f_s^*(\mu_0)$ on $[-1, 1]$ (`integral_azimuthalAvg_phaseResidual_eq_zero`, `integral_mul_azimuthalAvg_phaseResidual_eq_zero`). Under discrete-ordinates quadrature $\{\mu_m, w_m\}_{m=1}^{n_\mu}$, applying $2\pi \sum_{m=1}^{n_\mu} w_m (\cdot)$ and $2\pi \sum_{m=1}^{n_\mu} w_m \mu_m (\cdot)$ to the discrete high-order Eq. (16) cancels the residual prolongation term $\sum_m w_m F_{s,m,i,\alpha}^* \phi_{i,\alpha}$ and $\sum_m w_m \mu_m F_{s,m,i,\alpha}^* \phi_{i,\alpha}$ in general if and only if the quadrature set annihilates the $0$-th and $1$-st discrete moments of $\mu \mapsto f_{s,i}^*(\mu_{m'}, \mu)$ for every cell $i$ and incoming ordinate $m'$ (`QuadratureVanishesResidual` in [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)). Standard low-order quadratures (such as $S_2$, exact only to degree 3) satisfy the $P_1$/diffusion moment conditions $\sum_m w_m \mu_m^k = \int_{-1}^1 \mu^k\,d\mu$ ($k \le 3$) yet fail to annihilate higher-degree phase-function residuals.
- **Counterexample (`Errata.lean`)**:
  `Papers.arxiv_2607_03967.erratum_quadrature_residual_discrepancy` exhibits the normalized non-negative quartic phase function $f_s(\mu_0) = \frac{5}{4\pi}\mu_0^4$ ($f_{s,0} = 1$, degree 4) under $S_2$ Gauss–Legendre quadrature `s2Quadrature`, proving that $\sum_m w_m f_s^*(\mu_{m_0}, \mu_m) = \frac{14}{81} \ne 0$ and therefore `¬ QuadratureVanishesResidual s2Quadrature (fun _ ↦ fs)`.
- **Formalized statement**:
  The discrete moment-consistency and equivalence theorems (`discreteHighOrderLLD_moments_eq_discreteLOSMLLD`, `discreteNSM_moments_eq`, `discreteNSM_iff_discreteBTE`) state `QuadratureVanishesResidual quad fs` explicitly as a hypothesis, and `quadratureVanishesResidual_of_natDegree` and `quadratureVanishesResidual_doubleS8_forwardPeaked` in [BenchmarkWitness.lean](Papers/arxiv_2607_03967/BenchmarkWitness.lean) prove that any $2(M+1)$-point composite double-$S_{M+1}$ Gauss–Legendre quadrature with $\max(\deg f_s, 2) + 1 \le 2M + 1$ satisfies `QuadratureVanishesResidual` (covering the Section 4 degree-10 phase function under double-$S_8$ quadrature, $11 \le 15$).

---

### Routine Formalization & Notation Clarifications

The following minor notational conventions in `arXiv:2607.03967v2` are handled directly in the formalization and are recorded for reader clarity:

1. **Oriented Right-Boundary Inflow Integrals (Section 2, Eq. (6) and Algorithm 1, lines 143 and 194)**: The definitions $J_{in}^- = -2\pi \int_0^{-1} \mu \psi_{in}^-(\mu)\,d\mu$ and $\phi_{in}^- = -2\pi \int_0^{-1} \psi_{in}^-(\mu)\,d\mu$ use oriented integration limits from $0$ to $-1$, equivalent to $2\pi \int_{-1}^0 \mu \psi_{in}^-(\mu)\,d\mu$ and $2\pi \int_{-1}^0 \psi_{in}^-(\mu)\,d\mu$ (`inflowCurrentNeg_eq_neg_integral_zero_neg_one`, `inflowFluxNeg_eq_neg_integral_zero_neg_one` in [ContinuousNSM.lean](Papers/arxiv_2607_03967/ContinuousNSM.lean)).
2. **Boundary Cell Index Convention (Section 3, Eqs. (19)–(20), lines 258–272)**: While cells are indexed $i = 1, \dots, n_x$ in line 216, Eq. (19) writes $i = 0$ for the left domain boundary cell and Eq. (20) writes $i = n_x$ for the right domain boundary cell. In 0-based indexing `i : Fin mesh.nx` (`upwindCellTrace` in [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)), these correspond to `i.val = 0` and `i.val = mesh.nx - 1`.
3. **Parenthesis Typo in Eq. (16) (Section 3, line 236)**: Eq. (16) contains a stray closing parenthesis in `+ \Delta x_i \sigma_{t,i} \Big) \mathbb{M} \boldsymbol{\psi}_{m,i}`.
4. **Normalization Constant of the Section 4 Phase Function (Section 4, lines 303–305)**: Section 4 writes $f_s(\mu_0) = (1 + \mu_0)^{10}$ without its normalization prefactor and reports rounded 5-decimal values $f_{s,1} = 0.83333$ and $f_{s,2} = 0.57692$. Normalized so that $f_{s,0} = 2\pi \int_{-1}^1 f_s(\mu_0)\,d\mu_0 = 1$, the exact phase function is $f_s(\mu_0) = \frac{11}{4096\pi}(1 + \mu_0)^{10}$ (`forwardPeakedPhase`) with exact rational Legendre coefficients $f_{s,0} = 1$, $f_{s,1} = \frac{5}{6}$, and $f_{s,2} = \frac{15}{26}$ ([BenchmarkWitness.lean](Papers/arxiv_2607_03967/BenchmarkWitness.lean)).

## Source & Attribution

- **Title**: *Second-Moment Method for Transport Problems with Anisotropic Scattering*
- **Author(s)**: India J. Allan, Dmitriy Y. Anistratov (Department of Nuclear Engineering, North Carolina State University)
- **Copyright**: Copyright © 2026 India J. Allan, Dmitriy Y. Anistratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.03967 (`arXiv:2607.03967v2`, submitted July 28, 2026); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

The preprint formulates a two-level Nonlinear Second-Moment (NSM) acceleration method for the steady-state one-group 1D slab Boltzmann transport equation (BTE) with general anisotropic scattering, discretizes both the high-order transport equation and the low-order second-moment (LOSM) equations via the lumped linear-discontinuous (LLD) Galerkin method, proves algebraic moment consistency and equivalence between the coupled NSM system and the BTE at both the continuous and discrete levels, and evaluates the method on a forward-peaked degree-10 scattering problem.

### Scope of Formalization

- **Continuous NSM Theory (Section 2 — Formalized)**:
  - Scattering angle kinematics $\mu_0(\mu, \mu', \gamma, \gamma')$, unit-interval bounds, $2\pi$-periodicity of azimuthal averaging, exact azimuthal averages of $P_0, P_1, P_2$, spherical $S^2$-invariance of polar moments, and vanishing $0$-th and $1$-st polar moments of the $P_2$-truncated phase residual $f_s^*$ ([SphericalScattering.lean](Papers/arxiv_2607_03967/SphericalScattering.lean)).
  - Angular moments ($\phi, J, P$), half-range incoming boundary currents/fluxes ($J_{in}^{\pm}, \phi_{in}^{\pm}$), Marshak boundary closures ($B_0, B_X$) and half-range boundary identities, nonlinear Eddington and phase-residual factors ($E(x), F_s^*(x, \mu)$), operator equivalence (`prolongedScatteringRHS_eq_directScatteringRHS`) and moment conservation (`moment0_prolongedScatteringRHS`, `moment1_prolongedScatteringRHS`), continuous pure-absorber $P_1$ energy identity and uniqueness (`continuousPureAbsorberP1_eq_zero`), full continuous equivalence (`continuousNSM_iff_bte`), and outer fixed-point iteration equivalence (`nsmFixedPoint_implies_continuousNSM`, `nsmFixedPoint_implies_continuousBTE`) ([ContinuousNSM.lean](Papers/arxiv_2607_03967/ContinuousNSM.lean)).
- **Discrete LLD NSM Theory (Section 3 — Formalized)**:
  - Non-uniform 1D spatial mesh (`SpatialMesh`), linear-discontinuous Lagrange basis functions, exact and row-sum lumped $L^2$ mass matrices, variational integration-by-parts identity (`variational_streaming_eq_lld`), LLD cell matrices ($\mathbb{L}^b, \mathbb{L}, \mathbb{M}$), symmetric positive angular quadrature sets (`AngularQuadrature`), upwind cell traces, discrete Eddington and residual factors, discrete prolonged vs. direct scattering operator equivalence (`discreteProlongedRHS_eq_discreteBTERHS`), discrete moment consistency (`discreteHighOrderLLD_moments_eq_discreteLOSMLLD`), and telescoping global particle conservation (`discreteLOSM_global_conservation`) ([LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean)).
  - Difference linearity of LOSM cell-face traces, discrete LLD pure-absorber $P_1$ energy identity and uniqueness (`discretePureAbsorberP1_energy_identity`, `discretePureAbsorberP1_eq_zero`), full discrete coupled NSM $\iff$ discrete $S_N$-LLD BTE equivalence (`discreteNSM_iff_discreteBTE`), and discrete fixed-point equivalence (`discreteNSMFixedPoint_implies_discreteBTE`) ([LLDEquivalence.lean](Papers/arxiv_2607_03967/LLDEquivalence.lean)).
- **Section 4 Benchmark Configuration & Joint Non-Vacuity (Scoped to Exact Problem Objects & Equilibrium Witnesses)**:
  - The empirical floating-point outer iteration runs reported in Tables 1–3 and Figures 1–3 (iteration counts and estimated contraction rates $\rho^{(s)}$ across $\sigma_t \in \{0.1, 1, 5, 10\}$ and $c \in \{0.5, 0.9, 1\}$) are not executed as numerical solver runs in Lean.
  - All underlying mathematical objects and hypotheses from Section 4 are formally constructed and verified in [BenchmarkWitness.lean](Papers/arxiv_2607_03967/BenchmarkWitness.lean): the normalized forward-peaked degree-10 phase function $f_s(\mu_0) = \frac{11}{4096\pi}(1 + \mu_0)^{10}$ (`forwardPeakedPhase`) with exact Legendre moments $f_{s,0} = 1$, $f_{s,1} = 5/6$, $f_{s,2} = 15/26$ and non-vanishing $P_2$ residual $f_s^*(-1) = -\frac{9}{26\pi} \ne 0$, composite double-$S_N$ and $16$-ordinate double-$S_8$ Gauss–Legendre quadratures (`doubleGaussLegendre`, `doubleS8Quadrature`, exact up to degree 15), exact quadrature annihilation of the degree-10 residual (`quadratureVanishesResidual_doubleS8_forwardPeaked`), the uniform $10$-cell mesh on $[0, 1]$ (`section4Mesh`), and explicit joint witnesses (`benchmark_section4_continuous_witness`, `benchmark_section4_doubleS8_witness`) satisfying all hypotheses of `continuousNSM_iff_bte` and `discreteNSM_iff_discreteBTE`.
- **Statement Discrepancies & Compiling Counterexamples**:
  - Four mathematical discrepancies in `arXiv:2607.03967v2` are documented in `## Formalization Notes` with compiling counterexamples on genuine carriers in [Errata.lean](Papers/arxiv_2607_03967/Errata.lean).

## Module Guide

| Module | Paper Section & Equations | Key Formalized Contents |
|:--- |:--- |:--- |
| [../arxiv_2607_03967.lean](Papers/arxiv_2607_03967/) | Umbrella module | Re-exports all six submodules under `Papers.arxiv_2607_03967` |
| [SphericalScattering.lean](Papers/arxiv_2607_03967/SphericalScattering.lean) | Sec. 2, Eqs. (5), (8), (11)–(12) | `scatteringCos`, `azimuthalAvg`, $S^2$-invariance (`integral_azimuthalAvg_eq`, `integral_mul_azimuthalAvg_eq`), `phaseLegendreCoeff`, `phaseResidual`, `phaseExpansion_eq` |
| [ContinuousNSM.lean](Papers/arxiv_2607_03967/ContinuousNSM.lean) | Sec. 2, Eqs. (1)–(13), Alg. 1 | `scalarFlux`, `angularCurrent`, `secondMomentClosure`, `marshak_left_identity`, `marshak_right_identity`, `eddingtonFactor`, `residualFactor`, `continuousPureAbsorberP1_eq_zero`, `continuousNSM_iff_bte`, `nsmFixedPoint_implies_continuousBTE` |
| [LLDDiscretization.lean](Papers/arxiv_2607_03967/LLDDiscretization.lean) | Sec. 3, Eqs. (14)–(25) | `SpatialMesh`, LD basis & `variational_streaming_eq_lld`, `AngularQuadrature`, `QuadratureVanishesResidual`, `discreteHighOrderLLD_moments_eq_discreteLOSMLLD`, `discreteLOSM_global_conservation` |
| [LLDEquivalence.lean](Papers/arxiv_2607_03967/LLDEquivalence.lean) | Sec. 3, Eqs. (14)–(25) & Alg. 1 | `discretePureAbsorberP1_energy_identity`, `discretePureAbsorberP1_eq_zero`, `discreteNSM_moments_eq`, `discreteNSM_iff_discreteBTE`, `discreteNSMFixedPoint_implies_discreteBTE` |
| [BenchmarkWitness.lean](Papers/arxiv_2607_03967/BenchmarkWitness.lean) | Sec. 4 problem setup | `forwardPeakedPhase` ($f_{s,0}=1, f_{s,1}=5/6, f_{s,2}=15/26, f_s^* \ne 0$), `doubleGaussLegendre`, `doubleS8Quadrature`, `quadratureVanishesResidual_doubleS8_forwardPeaked`, `section4Mesh`, `benchmark_section4_continuous_witness`, `benchmark_section4_doubleS8_witness` |
| [Errata.lean](Papers/arxiv_2607_03967/Errata.lean) | Secs. 2–3, Eqs. (1), (13), (16), (23), Alg. 1 | `erratum_continuous_two_pi_discrepancy`, `erratum_lld_streaming_dx_discrepancy`, `erratum_inflow_flux_two_pi_discrepancy`, `erratum_quadrature_residual_discrepancy` |

## Building

To build the complete formalization from the repository root:

```bash
lake build
```
