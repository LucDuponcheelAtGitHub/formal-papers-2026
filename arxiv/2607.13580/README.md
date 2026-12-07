# Filon Methods for Highly Oscillatory Controlled Quantum Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Spencer Lee and Daniel Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems* (`arXiv:2607.13580v2`, 2026).

## Formalization Notes

1. **Unforced Rabi oscillator solutions (`Section 2`, Eq. (2.4) / `eq:rabi-lab-solution-no-control`)**
   - **Manuscript alignment (`arXiv:2607.13580v2`)**: In Section 2, Schrödinger's equation is stated as
     $$\frac{d}{dt}\boldsymbol{\psi}(t) = -\mathrm{i} H(t)\boldsymbol{\psi}(t)$$
     (Eq. (2.1), `eq:schrodinger-equation`), with Rabi oscillator Hamiltonians
     $$H_{\mathrm{Lab}}(t) = \frac{\omega_0}{2}\sigma_z + E\cos(\omega t)\sigma_x, \qquad H_{\mathrm{RWA}}(t) = \frac{\Delta}{2}\sigma_z + \frac{E}{2}\sigma_x, \qquad \sigma_z = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$$
     (Eq. (2.3), `eq:rabi-lab-hamiltonian`). When $E = 0$, $H_{\mathrm{Lab}} = \mathrm{diag}(\omega_0/2, -\omega_0/2)$ and $H_{\mathrm{RWA}} = \mathrm{diag}(\Delta/2, -\Delta/2)$, so the exact unforced solutions with initial state $\boldsymbol{\psi}(0) = [\psi_a, \psi_b]^T$ are
     $$\boldsymbol{\psi}_{\mathrm{Lab}}(t) = \begin{bmatrix} e^{-\mathrm{i}\omega_0 t / 2}\psi_a \\ e^{\mathrm{i}\omega_0 t / 2}\psi_b \end{bmatrix}, \qquad \boldsymbol{\psi}_{\mathrm{RWA}}(t) = \begin{bmatrix} e^{-\mathrm{i}\Delta t / 2}\psi_a \\ e^{\mathrm{i}\Delta t / 2}\psi_b \end{bmatrix},$$
     matching Eq. (2.4) (`eq:rabi-lab-solution-no-control`) in `arXiv:2607.13580v2`. These solutions are defined and verified in [`Papers/arxiv_2607_13580/QuantumModels.lean`](Papers/arxiv_2607_13580/QuantumModels.lean) as `Papers.arxiv_2607_13580.rabiLabNoControlSol` (`isSchrodingerSol_rabiLabNoControlSol`) and `Papers.arxiv_2607_13580.rabiRwaNoControlSol` (`isSchrodingerSol_rabiRwaNoControlSol`).
   - **Historical `v1` sign-inversion checks**: An earlier preprint revision (`arXiv:2607.13580v1`) printed inverted exponent signs in Eq. (2.4), which the authors corrected in `v2`. For completeness, [`QuantumModels.lean`](Papers/arxiv_2607_13580/QuantumModels.lean) retains the opposite-sign expressions `rabiPrintedLabNoControl` and `rabiPrintedRwaNoControl` together with counterexamples `rabi_printed_lab_no_control_counterexample` and `rabi_printed_rwa_no_control_counterexample` confirming that those inverted-sign expressions do not satisfy Schrödinger's equation.

2. **Zero-frequency limit in the Filon error bound (`Section 3.1`, Theorem 3.1 / Eq. (3.7) / `eq:scalar-filon-convergence`)**
   - At $\omega = 0$, the quantity $\min(\Delta t^{s+2}, |\omega|^{-s-2})$ is interpreted via its $\omega \to 0$ limit $\Delta t^{s+2}$ (avoiding Lean's totalized `|0|⁻¹ = 0`). This is formalized in [`ScalarFilon.lean`](Papers/arxiv_2607_13580/ScalarFilon.lean) via `Papers.arxiv_2607_13580.filonScaleMin`, while nonzero-frequency specializations with the literal `min ((t₁ - t₀) ^ (s + 2)) (|ω|⁻¹ ^ (s + 2))` expression are provided in `scalarFilon_accuracy_of_ne_zero`, `matVecFilon_accuracy_of_ne_zero`, and `controlledFilon_local_error_of_ne_zero`.

3. **Controlled Filon shorthand notation (`Section 3.4`, Eq. (3.23) / `eq:controlled-filon-quadrature-timestep`)**
   - In Eq. (3.23), the shorthand $\mathcal{Q}_{\tilde{\boldsymbol{\omega}}_{k,l}}^s[\tilde{c}_{k,l} A_k, \boldsymbol{\psi}]$ denotes applying the shifted-frequency Filon quadrature to the carrier-modulated state $e^{\mathrm{i}\nu_{k,l} t}\boldsymbol{\psi}(t)$ whose envelope with respect to $\tilde{\boldsymbol{\omega}}_{k,l} = \boldsymbol{\omega} + \nu_{k,l}\mathbf{1}$ is $\boldsymbol{f}(t) = R(t)\boldsymbol{\psi}(t)$, matching the Controlled Filon linear system (Eq. (3.24)) and local truncation error bound (Corollary 3.6, Eq. (3.25)) formalized in [`MatrixFilon.lean`](Papers/arxiv_2607_13580/MatrixFilon.lean).

## Source & Attribution

- **Title**: *Filon Methods for Highly Oscillatory Controlled Quantum Systems*
- **Author(s)**: Spencer Lee, Daniel Appelö
- **Copyright**: Copyright © 2026 Spencer Lee, Daniel Appelö (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13580 (`arXiv:2607.13580v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Formalized**:
  - **Section 2** (Problem Description): time-dependent Schrödinger equation, norm preservation under Hermitian Hamiltonians, Rabi oscillator Hamiltonians in the laboratory and RWA frames, and exact unforced Rabi solutions (matching `arXiv:2607.13580v2`, with `v1` sign-inversion checks documented in `## Formalization Notes`).
  - **Section 3.1** (Scalar Filon Quadrature): two-point Hermite cardinal polynomials, quadrature rule, combined $\min(\Delta t^{s+2}, |\omega|^{-s-2})$ error bound (`Theorem 3.1`), and exactness on polynomials of degree at most $2s + 1$.
  - **Sections 3.2–3.4** (Matrix-Vector Filon, Filon for ODEs, Controlled Filon): carrier-envelope ansatz $\boldsymbol{f}(t) = R(t)\boldsymbol{\psi}(t)$, Picard integral quadrature, componentwise and $\ell^\infty$ error bounds (`Theorem 3.2`, `Corollary 3.3`), polynomial exactness (`Corollary 3.4`), Filon local truncation error (`Corollary 3.5`), exactness on autonomous diagonal systems, and Controlled Filon quadrature (`Corollary 3.6`).
  - **Sections 3.6–3.8** (Stability, Global Error, Computational Complexity): Dahlquist stability function $P_s(z) / Q_s(z)$, conjugate-mirror symmetry $Q_s(z) = \overline{P_s(-\bar z)}$, A-stability for $s = 0$ and $s = 1$, global error bound $\mathcal{O}(\Delta t^s \min(\Delta t^{s+2}, \omega_{\min}^{-s-2}))$, and GEMV / diagonal / AXPY operation counts (`Table 1`).
  - **Sections 4.1–4.2** (Numerical Experiment Models): Rabi experiment parameters, multi-qudit creation/annihilation operators, exact rotating-frame transformation, RWA control Hamiltonian, and the three-qudit CNOT gate physical parameters (`Table 2`) and ground-state eigenpair.
  - **Appendices A & B** (Explicit System Matrices): recursive state-derivative matrices $D_m(t)$, envelope derivative matrices $F_m(t)$, weight-phase matrices $W_{\mathrm{E}/\mathrm{I},j}^s$ and $W_{\mathrm{E}/\mathrm{I},j,k,l}^s$, carrier-absorption identities, explicit $s = 0, 1, 2$ system matrices $S_{\mathrm{E}}^s$, and gathered efficient implementations for Filon and Controlled Filon methods.
- **Out of Scope**:
  - Section 3.5 (qualitative literature discussion comparing Magnus, commutator-free Magnus, and Dyson/Birkhoff integrators).
  - Numerical ODE solver trajectories, convergence plots, and wall-clock/CPU timing experiments in Section 4 (Figures 1–5 and Table 3).

## Module Map

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Root export | [`Papers/arxiv_2607_13580.lean`](Papers/arxiv_2607_13580/) | Public re-export of all paper submodules |
| Sections 2, 4.1, 4.2 | [`QuantumModels.lean`](Papers/arxiv_2607_13580/QuantumModels.lean) | `IsSchrodingerSol`, `controlledHamiltonian`, `rabiLabHamiltonian`, `rabiRwaHamiltonian`, `rabiLabNoControlSol`, `rabiRwaNoControlSol`, `quditLowering`, `quditRotatingUnitary`, `quditRwaControlHamiltonian`, `cnot3LabDrift` |
| Section 3.1 | [`ScalarFilon.lean`](Papers/arxiv_2607_13580/ScalarFilon.lean) | `filonConstant`, `filonScaleMin`, `intervalSupNorm`, `scalarFilon_eq_oscExpIntegral_hermite`, `scalarFilon_accuracy`, `scalarFilon_poly_exact` |
| Sections 3.2–3.4 | [`MatrixFilon.lean`](Papers/arxiv_2607_13580/MatrixFilon.lean) | `carrierMatrix`, `envelopeVec`, `matVecFilonQuad`, `matVecFilon_accuracy`, `matVecFilon_simple_error`, `filon_timestep_local_error`, `controlledFilonStep`, `controlledFilon_local_error` |
| Sections 3.6–3.8 | [`FilonStability.lean`](Papers/arxiv_2607_13580/FilonStability.lean) | `filonStabilityP`, `filonStabilityQ`, `filonStability_s0_aStable`, `filonStability_s1_aStable`, `filon_global_error_order`, `controlledFilon_global_error_order`, `filon_saved_axpy_eq` |
| Appendices A & B | [`FilonSystemFormulas.lean`](Papers/arxiv_2607_13580/FilonSystemFormulas.lean) | `stateDerivMatrix`, `envelopeDerivMatrix`, `filonWeightPhaseLeft`, `filonSysMatrixLeft`, `filonSysMatrixLeft_efficient`, `controlledFilonGatherDiagLeft`, `controlledFilonSysMatrixLeft` |

### Reusable Library Modules (`PaperLib`)

General two-point Hermite interpolation, Birkhoff remainder bounds, and reference-interval Hermite–Filon quadrature are formalized in universe-polymorphic `PaperLib` modules:

- [`PaperLib/NumericalAnalysis/Quadrature/TwoPointHermite.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/TwoPointHermite.lean): two-point Hermite cardinal polynomials $h_{0,j}, h_{1,j}$ and interpolants on $[a, b]$ (`Quadrature.twoPointHermite`).
- [`PaperLib/NumericalAnalysis/Quadrature/BirkhoffRemainder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/BirkhoffRemainder.lean): Cauchy–Hermite and Birkhoff–Rolle remainder bounds in real Banach spaces (`Quadrature.norm_sub_twoPointHermite_le`, `Quadrature.norm_iteratedDerivWithin_sub_twoPointHermite_le`).
- [`PaperLib/NumericalAnalysis/Quadrature/HermiteFilon.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/HermiteFilon.lean): two-point Hermite–Filon quadrature weights and combined $\Delta t$ and $|\omega|^{-1}$ error bounds (`Quadrature.filonQuad`, `Quadrature.norm_oscExpIntegral_sub_filonQuad_le`).
