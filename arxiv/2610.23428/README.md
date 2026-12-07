# Accelerated Born Series for High-Frequency Strong Scattering by Weakly Non-Radial Media

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mirza Karamehmedović and Faouzi Triki, *Accelerated Born series for high-frequency strong scattering by weakly non-radial media* (`arXiv:2610.23428`).

## Scope

All definitions, intermediate lemmas, spectral evolution equations, WKB action conservation identities, non-radial perturbation theorems, minimax preconditioner existence and second-order cone programming (SOCP) formulations, and analytical test-case properties are formalized in Lean 4 inside `namespace Papers.arxiv_2610_23428` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical discretization benchmarks in Section 4 (piecewise-constant volume-potential grids, FFT fast matrix applications, finite-difference/PML timings, and SLSQP numerical runs) represent empirical solver experiments rather than continuous operator theorems and are not formalized.

## Module Map

- [`Papers/arxiv_2610_23428/VolumePotential.lean`](Papers/arxiv_2610_23428/VolumePotential.lean) — Domains $(0, L)$ and $B_R(0) \subset \mathbb{R}^d$ ($d \in \{2, 3\}$), admissible 1D and weakly non-radial $d$-dimensional media, wave-equation contrast reduction, Helmholtz fundamental solutions, and compact Hilbert–Schmidt volume potentials $V_a(k)$ on $L^2$.
- [`Papers/arxiv_2610_23428/Radiation.lean`](Papers/arxiv_2610_23428/Radiation.lean) — Exterior Sommerfeld outgoing radiation condition for the 2D and 3D volume potentials outside $\overline{B_R(0)}$.
- [`Papers/arxiv_2610_23428/PreconditionerMinimax.lean`](Papers/arxiv_2610_23428/PreconditionerMinimax.lean) — Modified Born series operator $M_\gamma(k) = (1 - \gamma)I + \gamma k^2 V_q(k)$, convergence criteria, existence of first-quadrant overrelaxation parameters $\gamma$ under upper-half-plane strong scattering, relative residual identities and stopping indices, minimax contraction metric $\varrho(\gamma)$ existence on compact admissible boxes, and 5-variable real SOCP equivalence and convexity.
- [`Papers/arxiv_2610_23428/WkbAction.lean`](Papers/arxiv_2610_23428/WkbAction.lean) — Lower-half-plane square-root branch $\sqrt{\cdot}$, affine homotopy profile $q_t(x) = (1 - t)q_0 + t q_{\mathrm{rad}}(x)$ with boundary positivity preservation, uniform $O(r)$ singularity cancellation for all real centrifugal constants $c_{\mathrm{ang}} \in \mathbb{R}$, and radial WKB action invariance.
- [`Papers/arxiv_2610_23428/OneDimGreen.lean`](Papers/arxiv_2610_23428/OneDimGreen.lean) — One-dimensional Lippmann–Schwinger equation, outgoing Green transform $G_k$, Green's representation identity, and equivalence between the classical outgoing 1D Helmholtz boundary-value problem and the Lippmann–Schwinger equation.
- [`Papers/arxiv_2610_23428/OneDimScattering.lean`](Papers/arxiv_2610_23428/OneDimScattering.lean) — Equivalence between 1D $L^2$ volume-potential eigenfunctions and the homogeneous Helmholtz boundary-value problem, geometric simplicity, strict upper-half-plane spectral localization $\operatorname{Im}\lambda > 0$ for all admissible $L^\infty$ media, and unconditional MBS convergence in 1D.
- [`Papers/arxiv_2610_23428/ConstMediumSpectrum.lean`](Papers/arxiv_2610_23428/ConstMediumSpectrum.lean) — Explicit parametrization of the constant-medium 1D spectral curve $\Lambda_0$ via the cutoff equation $T \sinh(\kappa T) = 1$ and the branches $S_- \cup S_+$.
- [`Papers/arxiv_2610_23428/SpectralPerturbation.lean`](Papers/arxiv_2610_23428/SpectralPerturbation.lean) — Complex-bilinear $L^2$ pairing, transpose eigenpair identity $(k^2 V_a(k))^T(a\varphi) = \lambda(a\varphi)$, affine operator homotopy $V_{q_t}(k) = V_{q_0}(k) + t V_{q_{\mathrm{rad}} - q_0}(k)$, Hellmann–Feynman spectral evolution ODE (including the complex logarithmic derivative form), and first-order non-radial spectral correction formula $\mu$.
- [`Papers/arxiv_2610_23428/WkbModes.lean`](Papers/arxiv_2610_23428/WkbModes.lean) — 1D Liouville–Green WKB ansatz and action conservation, 2D polar mode separation with cylindrical Hankel outgoing Robin boundary condition and action conservation for all $m \in \mathbb{N}_0$, and 3D spherical harmonic mode separation with spherical Hankel outgoing Robin boundary condition and action conservation.
- [`Papers/arxiv_2610_23428/RadialSymmetry.lean`](Papers/arxiv_2610_23428/RadialSymmetry.lean) — Rotational equivariance of radial volume potentials $V_{q_{\mathrm{rad}}}(k)$ in $d = 2, 3$, $O(d)$-invariance of eigenspaces along $q_t$, and linear independence and exact multiplicities ($1$ for $m = 0$, $2$ for $m \ge 1$, and $2\ell + 1$ for real and complex spherical harmonics).
- [`Papers/arxiv_2610_23428/NonRadialCorrection.lean`](Papers/arxiv_2610_23428/NonRadialCorrection.lean) — Almost-everywhere zero-mean angular perturbation property of $Q = (q - q_{\mathrm{rad}})/\eta$ and vanishing of the first-order spectral correction $\mu = 0$ on purely radial eigenmodes in $d = 2, 3$.
- [`Papers/arxiv_2610_23428/ScatteringBenchmarks.lean`](Papers/arxiv_2610_23428/ScatteringBenchmarks.lean) — Analytical verification of the Section 4 smooth bump profile $\beta$, compactly supported 1D and 2D sources, unconditional MBS convergence for all three 1D media ($5 + 5\sin(2\pi x)$, $1 + x^2$, and piecewise constant steps $\mathbf{1}_{[0, 1/3]} + 2\,\mathbf{1}_{[2/3, 1]}$), 2D weakly non-radial medium ($\eta = 0.12$, $\|Q\|_\infty = 1$), nonzero $m = 1$ spectral correction $\mu \ne 0$, and strict minimax contractivity at tail radius $\delta = 0.25$.

## Formalization Notes

- `SolvesScatteringPDE1D` and `SolvesScatteringPDEEuclidean` in `VolumePotential.lean` formalize the classical $C^2$ formulation of the scattering boundary-value problems, and `solvesScatteringPDE1D_iff_lippmannSchwinger1D` in `OneDimGreen.lean` proves equivalence with `LippmannSchwinger1D` for continuous $q, f$ and $C^2([0, L])$ solutions $u$, whereas the 1D spectral localization (`spectrum_volumePotential1D_im_pos`) and unconditional MBS convergence (`exists_mbs_convergence_1D`) in `OneDimScattering.lean` hold in full $L^2(0, L)$ generality for all bounded admissible $L^\infty$ media (including discontinuous step profiles such as `stepsMedium1D`) and all $L^2(0, L)$ sources.
- In `WkbModes.lean`, the leading-order WKB reductions, outgoing Robin boundary conditions, and exact action conservation laws ($H'(t) = 0$) are formalized directly for the scalar WKB spectral propagation differential equations (`SolvesWkbOde1D`, `SolvesWkbOde2D`, `SolvesWkbOde3D`), matching the paper's formal $o(1)$ high-frequency asymptotic step.

## Source & Attribution

- **Title**: *Accelerated Born series for high-frequency strong scattering by weakly non-radial media*
- **Creators / Authors**: Mirza Karamehmedović, Faouzi Triki
- **Copyright**: Copyright © 2026 Mirza Karamehmedović, Faouzi Triki
- **Preprint**: `arXiv:2610.23428v1` (<https://arxiv.org/abs/2610.23428>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, <https://creativecommons.org/licenses/by/4.0/>; legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind pursuant to CC BY 4.0 Section 5 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation / Modification Notice**: This directory is an AI-generated Lean 4 formalization and documentation adapted from the original preprint by translating mathematical definitions, theorem statements, and proofs into formal Lean 4 code.
- **Non-Endorsement**: No endorsement by the original authors or licensors is implied.
