# Formalization of `arXiv:2607.16735v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Approximate thermodynamics of the two-dimensional Ising model in an external magnetic field*
- **Author(s)**: Mathieu Gaudreault
- **Copyright**: Copyright © 2026 Mathieu Gaudreault (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.16735 (`arXiv:2607.16735v1`); DOI: https://doi.org/10.1088/1751-8121/adcd32; J. Phys. A: Math. Theor. 58 185001 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the analytical derivations, exact and
small-angle approximate thermodynamic formulas, transfer-matrix and Kaufman Bogoliubov spectral
theory, elliptic-integral reductions, critical-point analysis, mean-field and perturbative
susceptibility formulas, one-dimensional exact and approximate models, and Bortz–Kalos–Lebowitz
(BKL) Markov-chain spin-class dynamics in `manuscript_v6.0.tex`
(`arXiv:2607.16735v1`).

All declarations are scoped in `namespace Papers.arxiv_2607_16735` and built on canonical
carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Ising Hamiltonians, partition functions, Boltzmann weights, Gibbs measures, and Glauber flip
  rates (`PaperLib.Probability.StatisticalMechanics.IsingModel`,
  `PaperLib.Probability.StatisticalMechanics.IsingGlauber`);
- Pauli matrices and site operators (`TauCeti.LinearAlgebra.Matrix.Pauli`,
  `PaperLib.LinearAlgebra.QuantumInformation.PauliGroup`);
- Legendre complete elliptic integrals and derivatives
  (`TauCeti.Analysis.SpecialFunctions.EllipticIntegral.{Legendre,Asymptotic}`);
- Hyperbolic integrals, cotangent identities, and exponential/uniform clock distributions
  (`PaperLib.Analysis.SpecialFunctions.{HyperbolicCotangent,HyperbolicIntegrals}`,
  `TauCeti.Probability.Distributions.{Exponential.Basic,Uniform.Basic,Relations}`).

## Scope

- **Scope**: All mathematical definitions, identities, asymptotic limits, and analytical
  derivations across the main text (Sections II–V, Appendices A–B, Table I) and Supplementary
  Material (1D exact and approximate models, BKL Table S1, $H = 0$ and $J = 0$ validation limits)
  are formally proved. The paper's empirical Monte Carlo simulation measurements and plotted
  numerical comparisons (Section V, Figures 1–3, and Supplementary Figures S1–S5) are empirical
  plots rather than mathematical theorems and are not formalized.
- **Source discrepancies**: Three repairable discrepancies identified in `arXiv:2607.16735v1`
  (missing finite-volume factor $N = |V|$ in fluctuation-dissipation identities; reversed product
  and invalid minus-sign branch in the 2D transfer-matrix equation; domain non-preservation in the
  Appendix B linear change of variables) are documented with machine-checked counterexamples and
  repaired proofs in [Formalization Notes](#formalization-notes).

## Module Map

Exported via `Papers/arxiv_2607_16735.lean`:

| Module | Source correspondence (`manuscript_v6.0.tex`) | Content |
| --- | --- | --- |
| `LatticeHamiltonians.lean` | Sec. II, IV, Supp. | Periodic 1D ring and 2D torus coupling matrices, row/column energies, per-spin magnetization and energy observables |
| `ThermodynamicIdentities.lean` | Sec. II (`lines 79–98`), Sec. IV (`lines 380, 386`), Supp. (`lines 870, 874`) | Per-spin free energy, exact cumulant derivatives for $\mathcal{M}, \chi, U, C$, and finite-volume variance-scaling counterexamples (Erratum 1) |
| `IdealParamagnet.lean` | Supp. (`lines 909–922`) | Exact $J = 0$ partition factorization, product Gibbs measure, and ideal paramagnet validation formulas |
| `OnsagerSingleIntegral.lean` | App. B (`line 495`) | Onsager single log-cosine integral identity and Chebyshev even/odd hyperbolic-trigonometric products |
| `OnsagerDoubleIntegral.lean` | Sec. III.B (`line 295`), App. B (`lines 472–525`) | Onsager double integral, coordinate-domain counterexample (Erratum 3), rotated reduction, elliptic-modulus reduction, $O(1/n)$ Chebyshev convergence, and odd/even grid dominance |
| `PauliAlgebra.lean` | Sec. III.A, Supp. | Boolean-indexed Pauli algebra, matrix exponential rotations, and bridges to `TauCeti.pauli` |
| `KroneckerSiteOps.lean` | Sec. III.A | $n$-site Kronecker tensor-product operators, Pauli site matrices, commutation, and positivity |
| `JordanWignerClifford.lean` | Sec. III.B | Matrix exponential of involutions, global spin-flip operator $U$, Jordan–Wigner Majorana operators $\Gamma_k$, and Clifford anticommutation relations |
| `Approx2DFreeEnergy.lean` | Sec. III.B (`lines 250–316`), App. A–B | Effective coupling $\eta$, modulus $\kappa$, complementary modulus $\kappa'$, elliptic integral $I(\kappa)$, Legendre derivative identity, and approximate free energy $\beta F_a$ |
| `Approx2DThermodynamics.lean` | Sec. III.B (`lines 320–369`) | Approximate 2D magnetization $\mathcal{M}_a$, susceptibility $\chi_a$, internal energy $U_a$, specific heat $C_a$, exact derivative proofs, and $H = 0$ Onsager reductions |
| `Approx2DCritical.lean` | Sec. III.B–C (`lines 320–370`) | Critical inverse temperature $\beta_c$, critical locus $\kappa' = 0$, logarithmic and algebraic divergences of $\chi_a$ and $C_a$, and regularity of $\chi_a^{H=0}$ at $T_c$ |
| `MeanFieldPerturbative2D.lean` | Sec. V (`lines 398–406`) | Mean-field self-consistency equation, mean-field susceptibility $\chi^{\mathrm{MF}}$, and high-temperature perturbative susceptibility $\chi^{\mathrm{perturbative}}$ |
| `BKLSpinClasses.lean` | Sec. IV, Table I, Supp., Table S1 | Single-spin flip energy differences, neighbor-sum classification, 1D 6-class Table S1, and 2D 10-class Table I |
| `BKLSamplingClocks.lean` | Sec. IV, Table I, Supp., Table S1 | Class-count observable reconstruction, cumulative BKL rates, class-selection probabilities, and exponential waiting-time increment |
| `BKLMarkovDynamics.lean` | Sec. IV, Table I | Continuous-time Ising Markov generator, detailed balance for heat-bath and Metropolis rates, uniformized primitivity and spectral gap, and $3 \times 3$ torus witness |
| `OneDimIsingExact.lean` | Supp. (`lines 791–815`) | Exact 1D transfer matrix, quaternion factorization, largest eigenvalue, thermodynamic free-energy limit, and exact 1D thermodynamic formulas |
| `OneDimIsingApprox.lean` | Supp. (`lines 832–858`) | Small-angle 1D approximate transfer matrix, $1/2$ rescaling calculus, approximate 1D thermodynamics, and exact $J = 0$ coincidence |
| `TransferMatrix2DExact.lean` | Sec. III.A (`lines 123–236`) | Exact 2D transfer matrix $\mathcal{T} = V_2 V_1$, partition trace $Z = \operatorname{Tr}(\mathcal{T}^n)$, symmetric PSD similarity, quaternion factorizations, and Erratum 2 counterexamples/repairs |
| `TransferMatrix2DApprox.lean` | Sec. III.B (`lines 241–280`), App. A | Appendix A hyperbolic identities for $\omega$ and $\eta$, small-angle approximate transfer matrix $\mathcal{T}_a$, spin-flip commutation, and $Y^{\otimes n}$ symmetry |
| `KaufmanFermions.lean` | Sec. III.B (`lines 281–289`) | Jordan–Wigner complex fermions, discrete Fourier transform modes $\xi_r$, number operators $N_r$, parity sector projectors $P_\pm$, and Fourier decomposition of the $Z$-bond sum |
| `KaufmanFockProjectors.lean` | Sec. III.B (`line 289`) | Joint Fock occupation projectors, unit trace, configuration parity, diagonal exponential actions, and Kaufman hyperbolic-product sector trace identity |
| `KaufmanPairAlgebra.lean` | Sec. III.B (`lines 285–291`) | Dispersion $\gamma(\theta)$, Hermitian symmetrization $\mathcal{T}_{a,\mathrm{sym}}$, momentum-pair $\mathfrak{su}(2)$ algebra homomorphisms, and $2 \times 2$ Bogoliubov rotation |
| `KaufmanBogoliubov.lean` | Sec. III.B (`lines 285–291`) | Sector Bogoliubov unitary $U_\sigma$ over reflected momentum pairs and exact diagonalization of $P_\sigma \mathcal{T}_{a,\mathrm{sym}}$ |
| `KaufmanSpectrum.lean` | Sec. III.B (`lines 289–313`) | Exact spectral decomposition, Kaufman $\cosh$/$\sinh$ trace formulas, explicit eigenvectors and strict dominance of $\lambda_{\max}$, Onsager double-integral identity, $O(1/n)$ finite-size bounds, and thermodynamic limits |

## Formalization Notes

This file records discrepancies identified during formalization of Mathieu Gaudreault,
*Approximate thermodynamics of the two-dimensional Ising model in an external magnetic field*
(`arXiv:2607.16735v1`, `manuscript_v6.0.tex`). Each item is a
repairable discrepancy accompanied by a machine-checked counterexample on a genuine lattice carrier
and the corresponding repaired theorem under standard Lean axioms.

### 1. Missing volume factor $N = |V|$ in per-spin free energy and fluctuation-dissipation identities

- **Source location**: `manuscript_v6.0.tex`, Section II (`lines 79–98`),
  Section IV (`lines 380, 386`), and Supplementary Material (`lines 870, 874`), in `arXiv:2607.16735v1`.
- **Discrepancy**: Section II defines $\beta F = -\ln Z$ without dividing by the number of spins
  $N = |V|$, while expressing the per-spin magnetization and internal energy as
  $\mathcal{M} = -\partial F / \partial H$ and $U = \partial (\beta F) / \partial \beta$. Similarly,
  for the normalized per-spin observables $\mathcal{S} = N^{-1} \sum_i S_i$ and
  $\mathcal{E} = N^{-1} E$ in Section IV (`lines 380, 386`) and the Supplementary Material
  (`lines 870, 874`), the fluctuation formulas are written as
  $\chi = \beta \langle \Delta \mathcal{S}^2 \rangle$ and
  $C = \beta^2 \langle \Delta \mathcal{E}^2 \rangle$, omitting the factor $N = |V|$. For any finite
  lattice with $|V| > 1$ (and non-degenerate variance), the omitted factor yields strictly smaller
  values than the thermodynamic derivatives $\partial \mathcal{M} / \partial H$ and
  $-\beta^2 \partial U / \partial \beta$.
- **Machine-checked counterexamples** (`Papers/arxiv_2607_16735/ThermodynamicIdentities.lean`):
  - `Papers.arxiv_2607_16735.torus2_susceptibility_variance_lt_deriv`
  - `Papers.arxiv_2607_16735.torus2_specificHeat_variance_lt_deriv`
  - `Papers.arxiv_2607_16735.chain2_susceptibility_variance_lt_deriv`
  - `Papers.arxiv_2607_16735.chain2_specificHeat_variance_lt_deriv`
- **Repaired statements** (`Papers/arxiv_2607_16735/ThermodynamicIdentities.lean`):
  With the per-spin free energy `Papers.arxiv_2607_16735.isingFreeEnergyPerSpin` defined by
  $F = -(\beta |V|)^{-1} \ln Z$, the exact finite-volume identities include the factor $|V|$:
  $\chi = \beta |V| \langle \Delta \mathcal{S}^2 \rangle$ and
  $C = \beta^2 |V| \langle \Delta \mathcal{E}^2 \rangle$, proved in
  `Papers.arxiv_2607_16735.hasDerivAt_isingFreeEnergyPerSpin_field`,
  `Papers.arxiv_2607_16735.hasDerivAt_beta_mul_isingFreeEnergyPerSpin_beta`,
  `Papers.arxiv_2607_16735.isingSusceptibilityPerSpin_eq_variance`, and
  `Papers.arxiv_2607_16735.isingSpecificHeatPerSpin_eq_variance`.

### 2. Reversed transfer-matrix product and invalid sign branch in Eq.

- **Source location**: `manuscript_v6.0.tex`, Section III.A (`lines 209, 234`), in `arXiv:2607.16735v1`.
- **Discrepancy**: From the definition $\mathcal{T} = V_2 V_1$, Eq. (`line 234`) writes the product in the reversed order $V_1 V_2$ and carries a
  $\pm$ sign choice from `line 209`.
  1. For nonzero magnetic field $H \neq 0$, $V_1$ and $V_2$ do not commute, so $V_1 V_2 \neq V_2 V_1 = \mathcal{T}$.
  2. Moreover, the minus-sign branch $V_{1,-}$ obtained from $M_- = \exp(-\omega X')$ does not
     reproduce $\mathcal{T}$ or its traces: $V_{1,-} V_2 \neq V_2 V_1$ and
     $\operatorname{Tr}(V_{1,-} V_2) \neq \operatorname{Tr}(\mathcal{T})$ when $H \neq 0$.
- **Machine-checked counterexamples** (`Papers/arxiv_2607_16735/TransferMatrix2DExact.lean`):
  - `Papers.arxiv_2607_16735.transfer2DV1_mul_transfer2DV2_ne_transfer2D`
  - `Papers.arxiv_2607_16735.transfer2DV1Minus_mul_transfer2DV2_ne`
  - `Papers.arxiv_2607_16735.transfer2DV1Minus_mul_transfer2DV2_trace_ne`
- **Repaired statements** (`Papers/arxiv_2607_16735/TransferMatrix2DExact.lean`):
  Using the plus-sign branch $M_+$ (`singleTransferMPlus_eq_singleTransferM`), the exact transfer
  matrix satisfies $\mathcal{T} = V_2 V_1$ (`Papers.arxiv_2607_16735.transfer2D_eq_V2_mul_V1`).
  Although $V_1 V_2 \neq \mathcal{T}$ in general, $V_1 V_2$ is similar to $\mathcal{T}$ via $V_2$
  (`Papers.arxiv_2607_16735.transfer2DV2_mul_V1_V2`) and therefore has identical power traces
  $\operatorname{Tr}((V_1 V_2)^m) = \operatorname{Tr}(\mathcal{T}^m)$ for all $m \in \mathbb{N}$
  (`Papers.arxiv_2607_16735.transfer2DV1_mul_V2_pow_trace`).

### 3. Domain preservation in the Appendix B coordinate substitution

- **Source location**: `manuscript_v6.0.tex`, Appendix B (`\label{app:reduction}`, `line 478`), in
  `arXiv:2607.16735v1`.
- **Discrepancy**: Appendix B introduces the linear change of variables
  $\upsilon = \theta_1 + \theta_2 / 2$, $\upsilon' = \theta_1 - \theta_2 / 2$ and states that
  $0 \le \upsilon, \upsilon' \le \pi$ corresponds to $0 \le \theta_1, \theta_2 \le \pi$. Neither the
  stated map nor the unscaled rotation $(\theta_1 + \theta_2, \theta_1 - \theta_2)$ preserves
  $[0, \pi]^2$: at $(\theta_1, \theta_2) = (0, \pi) \in [0, \pi]^2$, both $0 - \pi/2 = -\pi/2$ and
  $0 - \pi = -\pi$ lie outside $[0, \pi]$.
- **Machine-checked counterexample** (`Papers/arxiv_2607_16735/OnsagerDoubleIntegral.lean`):
  - `Papers.arxiv_2607_16735.onsager_change_of_variables_counterexample`
- **Repaired statement** (`Papers/arxiv_2607_16735/OnsagerDoubleIntegral.lean`):
  The resulting rotated integral identity (`line 484`) is nevertheless exact because the integrand
  is $2\pi$-periodic and even in both arguments, so extending the domain to $[-\pi, \pi]^2$ and
  using periodicity on the fundamental parallelogram recovers the exact equality
  `Papers.arxiv_2607_16735.onsagerDoubleIntegral_eq_rotated` and the elliptic-modulus reduction
  `Papers.arxiv_2607_16735.onsagerDoubleIntegral_four_div_eq`.
