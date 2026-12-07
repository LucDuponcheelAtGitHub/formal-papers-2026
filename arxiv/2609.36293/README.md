# Delay-induced multistability in one-dimensional swarmalators with common intrinsic frequency

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Rommel Tchinda Djeudjo, Timoteo Carletti, and K. P. O'Keeffe, *Delay-induced multistability in one-dimensional swarmalators with common intrinsic frequency* (`arXiv:2609.36293v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Delay-induced multistability in one-dimensional swarmalators with common intrinsic frequency*
- **Author(s)**: Rommel Tchinda Djeudjo, Timoteo Carletti, Kevin P. O'Keeffe
- **Copyright**: Copyright © 2026 Rommel Tchinda Djeudjo, Timoteo Carletti, Kevin P. O'Keeffe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.36293 (`arXiv:2609.36293v1`); arXiv nlin.AO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical Scope**: Covers all mathematical definitions, coordinate and coupling transformations, symmetry and rescaling invariances, exact canonical collective state trajectories, active-mode and resonant-sector characteristic equations, exact stability regions and Hopf/marginal boundaries for the asynchronous, rotating synchronized, and phase-wave branches, zero-delay mutual exclusion, negative-$K$ bistability, full triple coexistence (tristability), and perturbation norms across Sections I–V and Appendices A–D.
- **Numerical Scope**: Finite-$N$ Runge–Kutta numerical time integrations, grid searches, and empirical diagnostic tables (Section III and Tables I–III) are empirical numerical experiments outside the analytical theorem scope.

## Module Structure

- [`Papers/arxiv-2609.36293.lean`](Papers/arxiv_2609_36293/): Public umbrella importing all five modules below.
- [`Model.lean`](Papers/arxiv_2609_36293/Model.lean): Delayed 1D swarmalator equations in original $(x_i, \theta_i)$ and sum/difference $(\xi_i, \eta_i)$ coordinates (`Eqs. (1)–(6)`), coupling map $K = (J' + K') / 2$, $J = (J' - K') / 2$, complex and scalar Kuramoto order parameters on `Dynamics.kuramotoMeanField` and `Dynamics.kuramotoOrderParam`, rotating-frame invariance for $\omega\tau \in 2\pi\mathbb{Z}$, dimensionless time rescaling for $J > 0$, and canonical collective state profiles.
- [`Asynchronous.lean`](Papers/arxiv_2609_36293/Asynchronous.lean): Global trajectory verification and active-mode linear stability for the asynchronous state (`Section IV.A`, `Eqs. (7)–(9)`), covering the negative-$K$ stability strip $\tau < \pi / (2\omega - K)$, the positive-$K$ incoherence lobes $K < \omega / (2m - 1)$ with $(4m - 3)\pi / (2\omega - K) < \tau < (4m - 1)\pi / (2\omega + K)$, exact Hopf crossings, zero-delay / zero-frequency instability for $K > 0$, and $\omega$-monotonicity of lobe ceilings and delay widths.
- [`Synchronized.lean`](Papers/arxiv_2609_36293/Synchronized.lean): Rotating synchronized branch self-consistency $\Omega = \omega + (J - K)\sin(\Omega\tau)$ (`Section IV.B`, `Eqs. (10)–(17)`), co-rotating linearization and symmetric/antisymmetric diagonalization with effective couplings $\mu_\pm = \cos(\Omega\tau)(K \pm J)$, Appendix B collective delay root location theorem for $\lambda + \mu_\pm(1 - e^{-\lambda\tau}) = 0$, exact linear stability criterion $c(K \pm J) > 0$, delay-stabilized repulsive synchronization ($K < -J$, i.e. $J' < 0$ and $K' < 0$), and marginal curves $\tau_n(K)$.
- [`PhaseWave.lean`](Papers/arxiv_2609_36293/PhaseWave.lean): Phase-wave branch equations for both orientations (`Section IV.C`, `Eqs. (18)–(28)`), Appendix A discrete Fourier resonant-sector projection and scalar characteristic equation $D(\lambda) = 0$, zero-delay stability characterization $0 < K < J$, Hopf boundary biquadratic frequency equation $4\nu^4 + K^2(4c^2 - 1)\nu^2 - c^2(J^2 - K^2)^2 = 0$, and Appendix C right-half-plane root bound $\lvert\lambda\rvert \le (3 + \sqrt{15}) / 2$.
- [`Multistability.lean`](Papers/arxiv_2609_36293/Multistability.lean): Pairwise disjointness of canonical stability regions at $\tau = 0$, asynchronous/synchronized bistability in the repulsive coupling regime ($K < -J$), constructive proof of genuine tristability where asynchronous, synchronized, and phase-wave branches are simultaneously linearly stable, and Appendix D perturbation norms.
