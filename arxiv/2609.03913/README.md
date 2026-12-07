# Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yu-Xin Xie**, *Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping*, `arXiv:2609.03913v1` (https://arxiv.org/abs/2609.03913).

All definitions, intermediate derivations, equations, and theorems are formalized inside `namespace Papers.arxiv_2609_03913` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Yu-Xin Xie, *Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping*, `arXiv:2609.03913v1` (2026).

### 1. Section III.A, Equation (4) (`m0903a.tex:72–75`): Complex Conjugation Sign on the Left-Hand Side

- **Location**: Section III.A (*Complex Potential and True Electric Field*), Equation (4), `m0903a.tex` lines 72–75.
- **Source statement**: With complex potential $\Omega(\zeta) = \varphi + \mathrm{i}\psi = V_0 \eta - \mathrm{i} V_0 \xi = -\mathrm{i} V_0 \zeta$ (Equation (3)) and physical electric field vector $\mathbf{E} = E_x + \mathrm{i} E_y = -\nabla\varphi$, Equation (4) writes
  $$E_x - \mathrm{i} E_y = -\overline{\left(\frac{\mathrm{d}\Omega}{\mathrm{d}z}\right)} = \frac{-\mathrm{i} V_0}{\overline{f'(\zeta)}}.$$
- **Mathematical note**: By the Cauchy-Riemann equations for $\Omega = \varphi + \mathrm{i}\psi$, the complex derivative is $\mathrm{d}\Omega/\mathrm{d}z = \partial_x \varphi - \mathrm{i}\partial_y \varphi = -E_x + \mathrm{i} E_y$, where $E_x = -\partial_x \varphi$ and $E_y = -\partial_y \varphi$. Taking the negative complex conjugate yields the physical complex electric field vector $\mathbf{E} = E_x + \mathrm{i} E_y$ rather than its conjugate $E_x - \mathrm{i} E_y$:
  $$E_x + \mathrm{i} E_y = -\overline{\left(\frac{\mathrm{d}\Omega}{\mathrm{d}z}\right)} = \frac{-\mathrm{i} V_0}{\overline{f'(\zeta)}}, \qquad E_x - \mathrm{i} E_y = -\frac{\mathrm{d}\Omega}{\mathrm{d}z} = \frac{\mathrm{i} V_0}{f'(\zeta)}.$$
  For an undeformed parallel-plate configuration $z = f(\zeta) = \zeta$ ($f'(\zeta) = 1$) with nonzero voltage $V_0 \ne 0$, $\varphi(x, y) = V_0 y$ gives $E_x = 0$ and $E_y = -V_0$, so $E_x - \mathrm{i} E_y = +\mathrm{i} V_0 \ne -\mathrm{i} V_0 = -\overline{(\mathrm{d}\Omega/\mathrm{d}z)}$. The electric field magnitude $|\mathbf{E}| = |V_0| / |f'(\zeta)|$ (`m0903a.tex:76`) and all subsequent results in Sections III.B–VII are unaffected.
- **Formalization & counterexample**:
  - Amended identities: `Papers.arxiv_2609_03913.neg_conj_physicalComplexPotentialDeriv` and `Papers.arxiv_2609_03913.physicalElectricField_cauchyRiemann` in `Papers/arxiv-2609.03913/ConformalElectrodynamics.lean`.
  - Compiling counterexample to the un-repaired LHS equality for $V_0 \ne 0$: `Papers.arxiv_2609_03913.eq4_lhs_conjugation_counterexample` in `Papers/arxiv-2609.03913/ConformalElectrodynamics.lean`.

### 2. Section VI.B, Equation (15) (`m0903a.tex:149–152`): Logarithmic Divergence at the Lower Limit $\lambda_1$

- **Location**: Section VI.B (*Exact Heteroclinic Orbit and Wall Width*), Equation (15), `m0903a.tex` lines 149–152.
- **Source statement**: Integrating the heteroclinic orbit ODE Equation (14) directly, Equation (15) writes the spatial profile as
  $$X(\lambda) = \frac{\sqrt{\varepsilon V_0^2 H}}{4\sqrt{3}} \int_{\lambda_1}^{\lambda} \frac{1}{\tilde{\lambda}^2 \sqrt{\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)}} \, \mathrm{d}\tilde{\lambda}.$$
- **Mathematical note**: Because $\lambda_1$ is a hyperbolic saddle point of the $C^2$ bistable landscape $\mathcal{L}_0$ ($\mathcal{L}_0'(\lambda_1) = 0$ and $\mathcal{L}_0''(\lambda_1) > 0$, as used in Section VII.B), the energy difference vanishes quadratically near $\lambda_1$: $\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1) = \Theta((\tilde{\lambda} - \lambda_1)^2)$. Consequently the integrand behaves like $\Theta((\tilde{\lambda} - \lambda_1)^{-1})$ near $\lambda_1$, so the definite integral with lower limit $\lambda_1$ diverges logarithmically for every $\lambda \in (\lambda_1, \lambda_2)$ (reflecting that the heteroclinic orbit approaches $\lambda_1$ asymptotically as $X \to -\infty$ rather than reaching $\lambda_1$ at finite $X$). Integrating instead from any interior reference stretch $\lambda_0 = \lambda(X_0) \in (\lambda_1, \lambda_2)$ gives the exact finite spatial displacement
  $$X(\lambda) - X(\lambda_0) = \frac{\sqrt{\varepsilon V_0^2 H}}{4\sqrt{3}} \int_{\lambda_0}^{\lambda} \frac{1}{\tilde{\lambda}^2 \sqrt{\mathcal{L}_0(\tilde{\lambda}) - \mathcal{L}_0(\lambda_1)}} \, \mathrm{d}\tilde{\lambda}.$$
  The BPS interface energy integral in Equation (16) (whose square root appears in the numerator) and the asymptotic decay lengths in Equation (17) are unaffected and remain finite and exact.
- **Formalization & counterexample**:
  - Repaired interior-anchored displacement definition and integration theorem: `Papers.arxiv_2609_03913.heteroclinicProfileDisplacement` and `Papers.arxiv_2609_03913.heteroclinicProfileX_eq_displacement` in `Papers/arxiv-2609.03913/HamiltonianHeteroclinic.lean`.
  - General non-integrability theorem at any quadratic saddle point: `Papers.arxiv_2609_03913.heteroclinicProfileKernel_not_intervalIntegrable_at_saddle` in `Papers/arxiv-2609.03913/HamiltonianHeteroclinic.lean`.
  - Concrete counterexample on the smooth bistable double-well model: `Papers.arxiv_2609_03913.eq15_bistableModel_lowerLimit_nonintegrable` in `Papers/arxiv-2609.03913/BpsAsymptoticDecay.lean`.

## Source & Attribution

- **Title**: *Electromechanical Domain Wall Propagation in Dielectric Elastomers: An Exact Geometric Resolution via Conformal Mapping*
- **Author(s)**: Yu-Xin Xie
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.03913 (`arXiv:2609.03913v1`); arXiv cond-mat.soft (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Source Correspondence

| Module | Paper Section(s) | Equations & Main Results Formalized |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.03913/ConformalElectrodynamics.lean` | Sections II–III | Parametric strip $\eta \in [-1/2, 1/2]$, plane-strain incompressibility ($\lambda_3 = 1, \lambda_2 = \lambda^{-1}, h = H/\lambda$), kinematic pull-back $\mathrm{d}\xi/\mathrm{d}X = \lambda / \lvert f'(\xi \pm \mathrm{i}/2)\rvert$ (**Eq. 1**), boundary mean curvature $\kappa(\xi) = \mathrm{Im}[\overline{f'(\zeta_0)}f''(\zeta_0)]/\lvert f'(\zeta_0)\rvert^3$ and equivalence to planar signed curvature (**Eq. 2**), strip complex potential $\Omega(\zeta) = V_0\eta - \mathrm{i}V_0\xi = -\mathrm{i}V_0\zeta$ (**Eq. 3**), physical electric field via Cauchy-Riemann and chain rule (**Eq. 4**, see `## Formalization Notes`), normal alignment on equipotential boundaries, and Maxwell normal traction $P_M = \frac{1}{2}\varepsilon\lvert\mathbf{E}\rvert^2 = \varepsilon V_0^2/(2\lvert f'(\xi\pm\mathrm{i}/2)\rvert^2)$ (**Eq. 5**). |
| `Papers/arxiv-2609.03913/MidplaneMetricExpansion.lean` | Section IV.A | Complex-analytic mid-plane Taylor expansion of the boundary metric modulus $|f'(\xi+\mathrm{i}/2)|$ for real-on-$\mathbb{R}$ analytic conformal maps with $o(\epsilon^2)$ remainder (**Eq. 7**). |
| `Papers/arxiv-2609.03913/VariationalTopologicalMass.lean` | Sections IV–V | Pulled-back potential energy functional $\Pi$ and transverse conformal strip slice pull-back (**Eq. 6**), Lagrangian coordinate transformation $\partial_\xi = (H/\lambda^2)\partial_X$ applied to $h = H/\lambda$, exact integration by parts annihilating $\lambda_{XX}$ under vanishing far-field gradients both at finite endpoints and as $R \to +\infty$ (**Eq. 8**), convergence to the localized 1D nonlinear $\sigma$-model Lagrangian $\mathcal{L} = \mathcal{L}_0(\lambda) + \frac{1}{2}M(\lambda)\lambda_X^2$ with topological mass $M(\lambda) = \varepsilon V_0^2 H / (24\lambda^4)$ (**Eqs. 9–10**), Gent hyperelastic strain energy $W(\lambda)$ and locking-stretch divergence barrier (**Eq. 11**), loss-of-ellipticity / spinodal instability condition (**Eq. 12**), and concrete Gent-model spinodal instability and re-stabilization. |
| `Papers/arxiv-2609.03913/HamiltonianHeteroclinic.lean` | Section VI | Legendre transform and spatial conservation of the Hamiltonian first integral $\mathcal{H} = \frac{1}{2}M(\lambda)\lambda_X^2 - \mathcal{L}_0(\lambda)$ along Euler-Lagrange solutions (**Eq. 13**), global conservation yielding far-field two-phase coexistence $\mathcal{L}_0(\lambda_1) = \mathcal{L}_0(\lambda_2)$ and topological immunity of the Maxwell equal-area rule, exact heteroclinic orbit ODE (**Eq. 14**), interior-anchored spatial displacement profile $X(\lambda) - X(\lambda_0)$ (**Eq. 15**, repaired per `## Formalization Notes`), and general saddle-point non-integrability theorem for the literal lower limit $\lambda_1$. |
| `Papers/arxiv-2609.03913/BpsAsymptoticDecay.lean` | Section VII | Bogomol'nyi-Prasad-Sommerfield (BPS) interface energy bound and exact whole-line saturation as $R \to +\infty$ (**Eq. 16**); Jacobian eigenvalue derivation of asymptotic decay lengths $\xi_i$ and thin-phase geometric compression $\xi_2/\xi_1 = (\lambda_1/\lambda_2)^2\sqrt{\mathcal{L}_0''(\lambda_1)/\mathcal{L}_0''(\lambda_2)}$ (**Eq. 17**); concrete bistable non-vacuity and Eq. 15 non-integrability counterexample; and an explicit smooth global heteroclinic orbit satisfying Eqs. (13)–(16) simultaneously with $\gamma > 0$. |
| `Papers/arxiv-2609.03913.lean` | All | Top-level umbrella module re-exporting all five submodules. |

## Verification Scope

- **Axiom footprint**: Strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.
- **Formalization notes**: Two minor statement discrepancies in `arXiv:2609.03913v1` (Equation (4) left-hand conjugation sign and Equation (15) logarithmic divergence at the saddle lower limit $\lambda_1$) are documented with compiling counterexamples and exact repairs in `## Formalization Notes`.
- **Figures**: Schematic conformal-mapping (`fig1.pdf`) and phase-plane heteroclinic topology (`fig2.pdf`) diagrams are represented analytically through the conformal strip geometry, boundary metric pull-back, and Hamiltonian phase-plane saddle/heteroclinic theorems.
