# A Phase-Field Model of Coupled Crack and Dislocations (`arXiv:2608.04781v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A phase field model of coupled crack and dislocations: emission, blunting, and the necessity of dissipative toughening*
- **Author(s)**: Khanh Chau Le, Thi My Kieu Tran
- **Copyright**: Copyright © 2026 Khanh Chau Le, Thi My Kieu Tran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04781 (`arXiv:2608.04781v1`); arXiv cond-mat.mtrl-sci (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of the analytical theorems, variational criteria,
convexity/proximal optimality guarantees, energetic shielding bounds, and benchmark parameter
relations from `arXiv:2608.04781v1` (`PCD_F.tex`). Every declaration lives in
`namespace Papers.arxiv_2608_04781` and is proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2608_04781.lean`](Papers/arxiv_2608_04781/): Root umbrella re-exporting all five
  modules below.
- [`VariationalModel.lean`](Papers/arxiv_2608_04781/VariationalModel.lean): Section 2 variational formulation (single-slip
  kinematics, symmetric trace-free Schmid tensor $\mathbf{P}$, signed GND density
  $\rho = b^{-1}\partial_s\beta$, isotropic plane-strain elastic energy with quadratic degradation
  $g(\alpha) = (1 - \eta)(1 - \alpha)^2 + \eta$, linear-plus-quadratic dislocation energy $\psi_d$,
  AT2 fracture energy $\psi_c$, optimal 1D AT2 profile $e^{-|d|/(2\ell)}$, notched-disk domain, and
  Mode I crack-tip $K$-field) and Section 3.1 global energetic stability equivalence for $\beta = 0$.
- [`CharacteristicSlice.lean`](Papers/arxiv_2608_04781/CharacteristicSlice.lean): Characteristic slice resolved shear stress
  $\tau(s)$, chord potential $Q(s)$, micro-stress $q(s)$, chord oscillation $\mathrm{osc}_{[0,L]} Q$,
  integration by parts along characteristic segments, and exact 1D variational duality for
  (i) pinned-pinned, (ii) pinned-free, and (iii) free-free boundary conditions.
- [`ChordCriterion.lean`](Papers/arxiv_2608_04781/ChordCriterion.lean): Orthogonal slip-coordinate frame rotation
  $\Phi_\varphi$, 2D-to-1D Fubini slicing reduction, tube-concentration necessity theorem,
  constrained-shear threshold $\gamma_{\mathrm{en}} = \frac{2k}{b\rho_s h}$ and small-grain
  energetic yield stress $\tau_y(d) = \frac{2 q_c}{d} = \frac{2\mu k}{b\rho_s d}$ ($d^{-1}$
  Hall–Petch scaling), boundary-exit transit slip cost ($BV$ limit vs positive quadratic hardening),
  and grazing-chord emission at curved free vs passivated surfaces (Appendix A).
- [`NumericalCertificates.lean`](Papers/arxiv_2608_04781/NumericalCertificates.lean): Monotone energy dissipation of
  staggered alternating minimization under damage irreversibility, block convexity of the
  $(\mathbf{u}, \beta)$ and $\alpha$ subproblems, ADMM soft-thresholding proximal update, KKT
  micro-stress equilibrium and residual certificate, exact AT2 equipartition identity, primal-gap
  energy bound, stress-intensity shielding increment lower bound
  $\Delta K_{\mathrm{shield}} = \kappa_{\mathrm{init}} - \kappa_c \ge (\sqrt{G_{\mathrm{init}}/G_c} - 1)\kappa_c$,
  and zero dissipative toughening for traveling-wave elastic-plastic solutions without plastic
  dissipation (Section 4, Section 6.3, and Appendix B).
- [`ValidationBenchmarks.lean`](Papers/arxiv_2608_04781/ValidationBenchmarks.lean): Calibration of tungsten parameters
  (coupled regime vs nucleation-controlled regime), exact Griffith limit ($\beta \equiv 0$) and AT2
  half-maximum band width $4\ell \ln 2$, surfing boundary-condition positive-lag rule, non-vacuity
  witnesses on the notched disk and pinned square, dimensionless analytical nucleation load
  $\bar v_{\mathrm{nucl}} = \frac{2 q_c}{\mathrm{osc}_{[0,L]} Q_1}$
  ($\bar v_{\mathrm{nucl}}^{\mathrm{pred}} = 0.00951$), two-stage regime partition, coupled tungsten
  shielding bracket, and traveling-wave energetic comparison (Section 2.4, Section 5, and Section 6).

## Scope

All analytical propositions, lemmas, variational characterizations, algebraic/integral bounds,
convexity and KKT optimality theorems, shielding inequalities, and calibrated numerical parameter
identities in `arXiv:2608.04781v1` are formalized under standard Lean axioms. Finite-element
discretization meshes, solver runtime timings, and empirical plots generated from numerical
simulations are outside the scope of the mathematical theorem statements.
