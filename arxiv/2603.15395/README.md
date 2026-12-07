# Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative Hamiltonians (`arXiv:2603.15395v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanjib Dey and Andreas Fring, *Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative Hamiltonians* (`arXiv:2603.15395v1`, `PUBohmian.tex`).

## Source & Attribution

- **Title**: *Quantum-classical diagnostics and Bohmian inequivalence for higher time-derivative Hamiltonians*
- **Author(s)**: Sanjib Dey, Andreas Fring
- **Copyright**: Copyright © 2026 Sanjib Dey, Andreas Fring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.15395 (`arXiv:2603.15395v1`); DOI: https://doi.org/10.3390/universe12070200; Universe 2026, 12(7), 200
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

All mathematical definitions, equations, spectral and stability theorems, normalizability criteria, dynamical regime classifications, and bi-Hamiltonian equivalence versus Bohmian inequivalence results in `arXiv:2603.15395v1` (`PUBohmian.tex`) are formalized in `namespace Papers.arxiv_2603_15395`:

- **Section 2 (Bohmian dynamics for a 2D ghost Hamiltonian and HTDTs)**: Madelung polar decomposition $\psi = R e^{iS/\hbar}$, equivalence between the generalized Schrödinger equation $i\hbar \partial_t \psi = [-\frac{\hbar^2}{2}\partial_i(G^{ij}\partial_j) + V]\psi$ and the coupled continuity and quantum Hamilton–Jacobi equations (for positive $C^2$ amplitudes $R > 0$ and $C^2$ phases $S$), equivariant derivation of the Bohmian guidance velocity $v = G \nabla S$, and first-order coordinate reduction $Q = (q, \dot q)$ for higher time-derivative systems.
- **Section 3 (Diagnostics of a coupled ghost oscillator model)**: Two-dimensional ghost Hamiltonian $H_{\mathrm{gh}} = \frac{1}{2}(p_x^2 - p_y^2) + \nu^2 x^2 + \Omega y^2 + g xy$, Gaussian wavepacket ansatz $\psi_g$, equivalence with the classical centre ODEs $\dot q_c = G p_c, \dot p_c = -C q_c$ and complex/real matrix Riccati equations $\dot K = -i(KGK - C)$, Bohmian guidance law $\nabla S = p_c - B(q - q_c)$, quantum potential $Q(q, t)$, first- and second-order internal deviation equations $\dot u = -GB u$ and $\ddot u = -G\Lambda u$, norm-squared growth rate $\frac{d}{dt}\|u\|^2 = 2 u^\top S_M u$, the mixed-signature obstruction ($\Lambda = 0 \implies \det C < 0$, so $C > 0 \implies \Lambda \neq 0$), $L^2(\mathbb{R}^2)$ square-integrability iff $A(t)$ is positive definite, and all five dynamical regimes of Sections 3.1.1–3.1.5 and Table 1 (rigid transport, quasi-semiclassical breathing evolution, unstable spiral regime, critical regime $\det C = 0$, and non-normalizable rigid transport).
- **Section 4 (Quantum ambiguities)**: Degenerate Pais–Uhlenbeck bi-Hamiltonian pair $(H_g, J_g)$ and $(H_2, J_2)$ ($\nu^2 \neq \Omega$), Poisson structure verification, exact coincidence of classical Hamiltonian vector fields and trajectories ($J_g \nabla H_g = J_2 \nabla H_2$), Poisson commutativity $\{H_g, H_2\}_{J_g} = \{H_g, H_2\}_{J_2} = 0$, invertibility of the kinetic tensor difference $\det(G_g - G_2) = \sqrt{2} - 3/2 \neq 0$, and strict inequivalence of Bohmian velocities, Bohmian trajectories, quantum-classical separations, and trajectory-evaluated quantum potentials $Q_{B,g}(t) \neq Q_{B,2}(t)$.
- **Numerical ensemble figures (Figures 1–6)**: Figures 1–6 in `PUBohmian.tex` display numerical trajectory ensembles and diagnostic time series; all underlying parameter configurations, spectral regimes, analytical trajectories, and joint non-vacuity witnesses are formalized in Lean.
- **Source statement discrepancies**: Two minor source discrepancies in `arXiv:2603.15395v1` (the parameter sign in the caption of Figure 5 and the kinetic factor-of-2 normalization in Section 4) are documented under `## Formalization Notes` below alongside verified counterexamples and sharp repairs.

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`Papers.arxiv_2603_15395`](Papers/arxiv_2603_15395/) | Full paper (`arXiv:2603.15395v1`) | Top-level umbrella module re-exporting all 7 submodules |
| [`MadelungBohm`](Papers/arxiv_2603_15395/MadelungBohm.lean) | Section 2 (Eqs. (2)–(12), Sec. 2.3) | Generalized divergence-gradient operators, Madelung equivalence, equivariant guidance law, HTDT first-order reduction |
| [`GhostGaussian`](Papers/arxiv_2603_15395/GhostGaussian.lean) | Section 3 & 3.1 (Eqs. (13)–(31)) | Ghost oscillator, Gaussian wavepacket Schrödinger/Riccati equivalence, internal deviation diagnostics, $\Lambda = 0$ obstruction |
| [`CentreSpectrum`](Papers/arxiv_2603_15395/CentreSpectrum.lean) | Section 3.1, 3.1.3–3.1.4, Section 4 | Matrix-exponential centre propagator, oscillatory boundedness, spiral eigenvalues, critical kernel runaway, Jordan-block runaway |
| [`NormalizabilityAndFlow`](Papers/arxiv_2603_15395/NormalizabilityAndFlow.lean) | Sections 1, 2.3, 3.1, 3.1.5 | Ostrogradsky/ghost unboundedness, $\frac{d}{dt}\|u\|^2 = 2 u^\top S_M u$, Grönwall eigenvalue bounds, $L^2(\mathbb{R}^2)$ iff $A(t) > 0$ |
| [`Regimes`](Papers/arxiv_2603_15395/Regimes.lean) | Sections 3.1.1–3.1.5, Table 1, Figs. 1–4 | Rigid transport, parametric family, Figure 1 & 2 witnesses, breathing quasi-semiclassical packet, non-normalizable sector |
| [`BiHamiltonian`](Papers/arxiv_2603_15395/BiHamiltonian.lean) | Section 4 (Eqs. (32)–(41)) | Bi-Hamiltonian classical equivalence vs. Bohmian velocity, trajectory, and quantum-potential inequivalence; factor-2 analysis |
| [`ErrataAndWitnesses`](Papers/arxiv_2603_15395/ErrataAndWitnesses.lean) | Sections 2.3, 3.1.3–3.1.4, 4, Figs. 3, 5, 6 | Figure 5 caption sign analysis & repair, critical regime summary, degenerate runaway, Figure 6 & Section 2.3 joint witnesses |

## Shared Mathematical Infrastructure

The formalization builds on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- `EuclideanSpace ℝ (Fin n)`, `fderiv`, `gradient`, `deriv`, `Matrix (Fin n) (Fin n) ℝ`, `Matrix.IsSymm`, `Matrix.PosDef`, `NormedSpace.exp`, and `MeasureTheory.MemLp` from `Mathlib`.
- Noncanonical Poisson operator fields, Hamiltonian vector fields, brackets, and divergence (`Dynamics.IsPoissonOperatorField`, `Dynamics.noncanonicalHamiltonianVec`, `Dynamics.noncanonicalBracket`, `Dynamics.divergence`) from `PaperLib.Dynamics.NoncanonicalPoisson.Basic`.
- Standard symplectic form (`TauCeti.stdSymplecticForm`) and Euclidean matrix operators (`Matrix.toEuclideanCLM`, `Matrix.toEuclideanCLE`) from `TauCeti.Geometry.Symplectic.{StandardCompatible,Hamiltonian.Basic}` and `TauCeti.Analysis.Matrix.EuclideanLin`.

## Formalization Notes

Two minor source statement discrepancies were identified in `arXiv:2603.15395v1` (`PUBohmian.tex`), both repairable under all standing and local assumptions of their sections and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parameter sign in the caption of Figure 5 (Section 3.1.3, `PUBohmian.tex:439`, vs. Figure 1, `PUBohmian.tex:396`, and `PUBohmian.tex:443-448`, `arXiv:2603.15395v1`):**
   - The caption of Figure 5 describes the unstable spiral regime as having "$\nu$ reduced by $0.1$ relative to Figure 1", where Figure 1 sets $\nu = 0.200703$, $\Omega = -0.105$, and $g = -0.0305556$.
   - Reducing $\nu$ by $0.1$ yields $\nu_{\mathrm{lit}} = 0.100703$, which gives characteristic discriminant $\Delta_{\mathrm{char}} = (\nu_{\mathrm{lit}}^2 + \Omega)^2 - g^2 > 0$, $\nu_{\mathrm{lit}}^2 - \Omega > 0$, and $g^2 - 4\nu_{\mathrm{lit}}^2 \Omega > 0$, placing the system strictly inside the purely oscillatory bounded regime rather than the unstable spiral regime. Increasing $\nu$ by $0.1$ to $\nu_{\mathrm{rep}} = 0.300703$ gives $\Delta_{\mathrm{char}} < 0$ and enters the unstable spiral regime.
   - Verified in [`ErrataAndWitnesses.lean`](Papers/arxiv_2603_15395/ErrataAndWitnesses.lean): `Papers.arxiv_2603_15395.erratum_fig5_caption_reduced_nu_bounded` (counterexample showing global boundedness for all centre trajectories at $\nu_{\mathrm{lit}}$) and `Papers.arxiv_2603_15395.erratum_fig5_caption_increased_nu_unstable` (sharp repair proving existence of an exponentially growing spiral mode at $\nu_{\mathrm{rep}}$).

2. **Kinetic factor-of-2 normalization and canonical quantization tensor in Section 4 (`PUBohmian.tex:545-644`, Eqs. (32), (37), (38), (40), vs. Section 2 Eqs. (2), (7), (11), `arXiv:2603.15395v1`):**
   - Equation (32) omits the overall $1/2$ factor, defining $H_g = p_x^2 - p_y^2 + \nu^2 x^2 + \Omega y^2 - (\nu^2 + \Omega)xy$ ($H_\alpha^{\mathrm{kin}} = p^\top G_\alpha p$ with $G_g = \mathrm{diag}(1, -1)$), whereas Eqs. (38) and (40) use $\dot q_{B,\alpha} = G_\alpha \nabla S_\alpha$ and the Section 2 factor $1/2$ convention rather than kinetic tensor $2 G_\alpha$.
   - For $H_g(q, p) = p^\top G_g p + V_g(q)$, the canonical velocity at $p = \nabla S(q, t)$ is $\partial H_g / \partial p = 2 G_g \nabla S(q, t) \neq G_g \nabla S(q, t)$ whenever $\nabla S(q, t) \neq 0$, and canonical quantization with $2 G_\alpha$ scales the Gaussian quantum potential by $2$. Similarly, quantizing $H_2$ using the standard symplectic structure $J_g$ rather than $J_2$ produces $4 G_2 C_2 = (\nu^2 - \Omega) I_2 \neq 4 G_g C_g$ whenever $\nu^2 + \Omega \neq 0$. Both the literal formulas ($G_\alpha$) and factor-2 repaired formulas ($2 G_\alpha$) are formalized, and all main Bohmian inequivalence conclusions hold under both conventions since $\det(G_g - G_2) = \sqrt{2} - 3/2 \neq 0$.
   - Verified in [`BiHamiltonian.lean`](Papers/arxiv_2603_15395/BiHamiltonian.lean): counterexamples and repairs `Papers.arxiv_2603_15395.erratum_biham_factor_two_mismatch`, `Papers.arxiv_2603_15395.exists_erratum_biham_factor_two_mismatch`, `Papers.arxiv_2603_15395.bihamQuantumPotential_repaired_eq`, `Papers.arxiv_2603_15395.erratum_biham_canonical_quantization`, `Papers.arxiv_2603_15395.erratum_biham_Gg_Cg_offdiag`, together with Bohmian inequivalence under both conventions (`Papers.arxiv_2603_15395.bohmianVelocity_biham_ne_of_grad_ne_zero`, `Papers.arxiv_2603_15395.bohmianVelocity_biham_canonical_ne_of_grad_ne_zero`, `Papers.arxiv_2603_15395.bohmianTrajectory_biham_ne_of_same_init`, `Papers.arxiv_2603_15395.bohmianTrajectory_biham_canonical_ne_of_same_init`, `Papers.arxiv_2603_15395.bihamTrajQuantumPotential_ne_of_same_init`, `Papers.arxiv_2603_15395.bihamTrajQuantumPotential_repaired_ne_of_same_init`).
