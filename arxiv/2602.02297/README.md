# Spectral Analysis of Brownian Motion with its Rheological Analogues (`arXiv:2602.02297v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical derivations, viscous–viscoelastic correspondence principle, and closed-form power spectral density formulas in Nicos Makris, *Spectral Analysis of Brownian Motion with its Rheological Analogues* (`arXiv:2602.02297v1`).

## Source & Attribution

- **Title**: *Spectral Analysis of Brownian Motion with its Rheological Analogues*
- **Author(s)**: Nicos Makris
- **Copyright**: Copyright © 2026 Nicos Makris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02297 (`arXiv:2602.02297v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all analytical derivations, rheological network constitutive equations, complex dynamic moduli and fluidities, closed-form power spectral density (PSD) formulas, and specialization/asymptotic limits in `arXiv:2602.02297v1` (equations (1)–(72) and rheological network diagrams in Figures 2, 3, 5, 6, 8, and 10), verified under standard Lean axioms with zero `sorry`s on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LaplaceTransform.realLaplaceTransform`, `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDeriv`, `TauCeti.Real.erfc` with its entire complex analytic continuation `complexErfc`, and principal-branch complex powers `(Complex.I * ω) ^ α`):

1. **Kinematic & Spectral Foundations (Eqs. (1)–(17))**:
   - Ensemble velocity correlation $\langle v(\xi)v(\xi + t)\rangle$, ensemble mean-square displacement $\langle \Delta r^2(t)\rangle$ and its derivative at $t = 0$, Stokes drag $\zeta = 6\pi R\eta$, dissipation time $\tau = m / (6\pi R\eta)$, distributed inertance $m_R = m / (6\pi R)$, and mass-normalized Langevin equation equivalence.
   - Ornstein's all-time-scale mean-square displacement $\langle \Delta r^2(t) \rangle$, its first and second time derivatives, recovery of the exponential velocity autocorrelation function $\langle v(0)v(t) \rangle = \frac{N k_B T}{m} e^{-t/\tau}$, and comparison with Einstein's long-time diffusive regime.
   - One-sided Laplace-transform differentiation identities $\mathcal{L}\{f'\}(s) = s\mathcal{L}\{f\}(s) - f(0)$ and $s^2\mathcal{L}\{M\}(s) = \mathcal{L}\{M''\}(s) + s M(0) + M'(0)$ via `LaplaceTransform.realLaplaceTransform`, yielding $\mathcal{L}\{V\}(s) = \frac{1}{2}\mathcal{L}\{M''\}(s)$, time-domain inversion $\langle v(0)v(t)\rangle = \frac{1}{2}\frac{d^2\langle\Delta r^2(t)\rangle}{dt^2}$ (Eq. (10)) via Lerch uniqueness, and explicit verification on Ornstein's MSD and viscous VACF.
   - Two-sided Fourier differentiation identities for first, second, and third derivatives, the general even-spectrum identity $S(\omega) = \frac{1}{\pi}\int_0^\infty \psi(t)\cos(\omega t)\,dt = 2\,\mathrm{Re}\{\phi(\omega)\}$, and explicit Lorentzian spectral evaluations for memoryless Newtonian fluids.

2. **Viscous–Viscoelastic Correspondence Principle (Eqs. (18)–(24))**:
   - Generalized Langevin equation $m\,dv/dt + \int_0^t \zeta(t-\xi)v(\xi)\,d\xi = f_R(t)$, fluctuation–dissipation correlation $\langle f_R(t)f_R(0)\rangle = k_B T \zeta(t)$, and kernel-integral Stokes impedance $\mathcal{Z}(\omega)$ for causal kernels.
   - Parallel viscoelastic–inerter network modulus $\mathcal{G}(\omega) = \mathcal{G}_{\mathrm{ve}}(\omega) - m_R\omega^2$, generalized Stokes impedance $\mathcal{Z}(\omega) = 6\pi R\,\mathcal{G}_{\mathrm{ve}}(\omega)/(i\omega)$, complex compliance $\mathcal{J}(\omega) = 1/\mathcal{G}(\omega)$, complex creep function $\mathcal{C}(\omega) = \mathcal{J}(\omega)/(i\omega)$, and complex dynamic fluidity $\varphi(\omega) = i\omega/\mathcal{G}(\omega)$.
   - Mason–Weitz MSD spectrum, time-domain correspondence $\langle \Delta r^2(t) \rangle = \frac{N k_B T}{3\pi R} J(t)$, and the general Brownian motion power spectral density theorem $\mathcal{S}(\omega) = 2\,\mathrm{Re}\{\mathrm{VAC}(\omega)\} = \frac{N k_B T}{3\pi R}\mathrm{Re}\{\varphi(\omega)\}$.

3. **Inertoviscous Fluid & Harmonic-Trap Kelvin Solid (Eqs. (25)–(34), Figs. 2–4)**:
   - **Inertoviscous fluid** (dashpot $\eta \parallel$ inerter $m_R$, Eqs. (25)–(28), Fig. 2): time-domain constitutive law, two-sided Fourier derivation of $\mathcal{G}(\omega)$, complex fluidity, and recovery of the Newtonian Lorentzian PSD.
   - **Inertoviscoelastic Kelvin solid / harmonic trap** (spring $G \parallel$ dashpot $\eta \parallel$ inerter $m_R$, Eqs. (29)–(34), Figs. 3–4): mass-normalized harmonic trap equation, underdamped/critically damped/overdamped trichotomy, dimensionless parameter identity $\omega_R\tau = \frac{1}{\eta}\sqrt{\frac{Gm}{6\pi R}}$, Fourier-transform derivation of $\mathcal{G}(\omega)$, complex fluidity and closed-form PSD for $G \neq 0 \lor \omega \neq 0$, zero-frequency trapped-particle limit, and $G = 0$ Newtonian reduction.

4. **Maxwell & Jeffreys Viscoelastic Fluids (Eqs. (35)–(51), Figs. 1, 5–7)**:
   - **Maxwell fluid + parallel inerter** (series $(G, \eta) \parallel$ inerter $m_R$, Eqs. (35)–(42), Figs. 1 & 5): relaxation modulus, Fourier-integral derivation of $\mathcal{G}_{\mathrm{ve}}(\omega)$ and $\mathcal{Z}(\omega)$, third-order constitutive ODE via `HasDerivAt`, Fourier-transform derivation of $\mathcal{G}(\omega)$, correspondence equivalence, full complex fluidity $\varphi(\omega)$ (both real and imaginary parts), closed-form PSD for $\omega \neq 0$, and high-stiffness asymptotic limit $G \to \infty$ recovering the Newtonian viscous PSD.
   - **Jeffreys fluid + parallel inerter** (Maxwell $(G, \eta) \parallel$ dashpot $\eta_\infty \parallel$ inerter $m_R$, Eqs. (43)–(51), Figs. 6 & 7): relaxation-kernel decomposition (Eq. (43)), three-branch constitutive ODE via `HasDerivAt`, Fourier-transform derivation of $G(\omega)$, correspondence equivalence, complex fluidity, closed-form PSD for $\omega \neq 0$, and $\eta_\infty = 0$ ($\xi = 0$) specialization recovering the Maxwell fluid PSD.

5. **Subdiffusive Scott Blair Springpot Model (Eqs. (52)–(62), Figs. 8–9)**:
   - Canonical Riemann–Liouville fractional integral and derivative (`MeasureTheory.riemannLiouvilleIntegral` / `riemannLiouvilleDeriv`), step-strain relaxation modulus $G_{\mathrm{ve}}(t)$ and creep compliance $J_{\mathrm{ve}}(t)$ with Laplace reciprocity $\mathcal{L}\{G_{\mathrm{ve}}\}(s)\mathcal{L}\{J_{\mathrm{ve}}\}(s) = 1/s^2$.
   - Principal-branch complex power polar form $(i\omega)^\alpha = \omega^\alpha(\cos(\alpha\pi/2) + i\sin(\alpha\pi/2))$, complex dynamic fluidity, closed-form PSD, and both $\alpha = 0$ elastic-spring and $\alpha = 1$ Newtonian viscous specializations.

6. **Dense Viscous Fluid with Hydrodynamic Memory (Eqs. (63)–(72), Figs. 10–11)**:
   - Boussinesq–Basset memory parameters, fractional calculus rewrite $I^{1/2}[v'] = D^{1/2}v$ via `MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add`, and equivalence with the fractional Langevin equation (Eqs. (63)–(66)).
   - Complex-valued Widom–Hinch roots $a, b \in \mathbb{C}$ and entire `complexErfc` (extending `TauCeti.Real.erfc`) velocity autocorrelation function (Eqs. (67)–(68)), unconditional Vieta relations, real-valuedness in both real-root ($4\zeta M \le z^2$) and complex-conjugate-root ($z^2 < 4\zeta M$) regimes, Laplace transform $\mathcal{L}\{\langle v(0)v(t)\rangle\}(s) = N k_B T / (Ms + z\sqrt{s} + \zeta)$, and partial-fraction bridge to $\varphi(\omega)$.
   - Parallel dashpot $\eta \parallel$ inerpot $\mu_{3/2} \parallel$ inerter $m_R$ constitutive law (Eq. (69), Fig. 10), dimensionless density ratio $\gamma = \frac{\eta m_R}{\mu_{3/2}^2} = \frac{1}{9}(1 + \frac{2\rho_p}{\rho_f})$, closed-form PSD (Eqs. (70)–(72)), zero-memory Newtonian reduction, and melamine-in-water ($\gamma = 0.46$) / melamine-in-acetone numerical checks.

## Formalization Notes

Five minor typographical and algebraic discrepancies were noted in the compiled LaTeX source of `arXiv:2602.02297v1` (`name.tex`). Each is verified by a concrete counterexample under standard Lean axioms in `Papers.arxiv_2602_02297.ErrataVerification`, and the sharp repaired statements are proved in the main formalization modules:

1. **Prefactor and $\tau$ cancellation in $\mathrm{VAC}(\omega)$ — Eq. (13) (`name.tex:174–180`, `arXiv:2602.02297v1`)**:
   Eq. (13) writes $\mathrm{VAC}(\omega) = \frac{N k_B T}{m}\frac{1}{2\pi}\int_0^\infty e^{-t/\tau}e^{-i\omega t}\,dt = \frac{N k_B T}{6\pi R\eta}\frac{\tau}{1 + i\omega\tau}$ with $\tau = \frac{m}{6\pi R\eta}$. Because $\int_0^\infty e^{-(1/\tau + i\omega)t}\,dt = \frac{\tau}{1 + i\omega\tau}$ and $m = 6\pi R\eta\tau$, the factor $\tau$ cancels against $1/m$ and the factor $\frac{1}{2\pi}$ remains, so the exact value of the integral on line 178 is $\frac{1}{2\pi}\frac{N k_B T}{6\pi R\eta}\frac{1}{1 + i\omega\tau}$. Verified by `Papers.arxiv_2602_02297.erratum_eq13_counterexample` and proved in sharp form in `Papers.arxiv_2602_02297.oneSidedFourier_viscousVACF`.
2. **Fourier normalization convention in $S(\omega)$ and $\mathcal{Z}(\omega)$ — Eqs. (15) & (20) (`name.tex:202–207, 276–285`, `arXiv:2602.02297v1`)**:
   Eq. (15) writes $\frac{1}{2\pi}\int_{-\infty}^\infty \langle v(0)v(|t|)\rangle e^{-i\omega t}\,dt = \frac{N k_B T}{3\pi R\eta}\frac{1}{1 + (\omega\tau)^2}$, omitting the prefactor $\frac{1}{2\pi}$ relative to the integral on line 204; similarly, Eqs. (20)–(23) print $\frac{1}{2\pi}$ in the forward integral definitions (matching the unnormalized inverse transform in Eq. (22), formalized in `timeDomain_correspondence_principle_of_fourier`), while the closed-form evaluations in Eqs. (15), (17), (20)–(21), (23)–(24), and (28) correspond to the unnormalized forward Fourier transform $\int_{-\infty}^\infty (\cdot) e^{-i\omega t}\,dt$. Verified by `Papers.arxiv_2602_02297.erratum_eq15_normalization_counterexample` and proved in both normalizations in `Papers.arxiv_2602_02297.twoSidedEvenPSD_viscousVACF` and `Papers.arxiv_2602_02297.networkImpedance_eq_two_pi_mul_fromKernel_of_causal`.
3. **Denominator symbol in $\mathrm{Re}\{\mathrm{VAC}(\omega)\}$ — Eq. (17) (`name.tex:232`, `arXiv:2602.02297v1`)**:
   Eq. (17) prints $\mathrm{Re}\{\mathrm{VAC}(\omega)\} = \frac{N k_B T}{6\pi k\eta}\frac{1}{1 + (\omega\tau)^2}$ with $k$ in the denominator in place of the sphere radius $R$ ($\frac{N k_B T}{6\pi R\eta}\frac{1}{1 + (\omega\tau)^2}$). Verified by `Papers.arxiv_2602_02297.erratum_eq17_radius_counterexample` and proved in sharp form in `Papers.arxiv_2602_02297.re_unnormalizedOneSidedFourier_viscousVACF`.
4. **Imaginary part of the Maxwell–inerter complex dynamic fluidity — Eq. (41) (`name.tex:715`, `arXiv:2602.02297v1`)**:
   In expanding $\varphi(\omega) = \frac{1}{m_R}\frac{\tau\omega_R^2 + i\omega}{(\omega_R^2 - \omega^2) + i\omega\tau\omega_R^2}$, line 715 writes the numerator as $\tau\omega_R^4 + i\omega(\omega_R^2 - \omega^2)$, omitting the term $-\omega(\omega_R\tau)^2\omega_R^2$ in the imaginary part (while the real part $\tau\omega_R^4$ used to obtain the power spectral density in Eq. (42) is exact). Verified by `Papers.arxiv_2602_02297.erratum_eq41_imag_counterexample` and proved in full complex form (both real and imaginary parts) in `Papers.arxiv_2602_02297.maxwellInerterFluidity_eq` and `Papers.arxiv_2602_02297.maxwellInerterFluidity_re`.
5. **Dimensionless frequency expression in Figure 11 caption (`name.tex:1412`, `arXiv:2602.02297v1`)**:
   The caption of Figure 11 prints $\omega\lambda = \omega\left(\frac{m_R}{\mu_{3/2}^2}\right)^2$ with an extraneous square on $\mu_{3/2}$, whereas lines 1354 and 1386 define $\lambda = \left(\frac{m_R}{\mu_{3/2}}\right)^2$ so that $\omega\lambda = \omega\left(\frac{m_R}{\mu_{3/2}}\right)^2$. Verified by `Papers.arxiv_2602_02297.erratum_fig11_caption_counterexample` and used consistently in `Papers.arxiv_2602_02297.hydrodynamicMemoryPSD_eq`.

## Section-to-Module Map

| Source Section (`arXiv:2602.02297v1`) | Equations & Figures | Lean 4 Module |
| :--- | :--- | :--- |
| Lerch Uniqueness for Real Laplace Transform | Eq. (10) inversion | [`Papers/arxiv_2602_02297/LaplaceUniqueness.lean`](Papers/arxiv_2602_02297/LaplaceUniqueness.lean) |
| Introduction & Power Spectrum and Correlations | Eqs. (1)–(17) | [`Papers/arxiv_2602_02297/SpectralKinematics.lean`](Papers/arxiv_2602_02297/SpectralKinematics.lean) |
| Viscous–Viscoelastic Correspondence Principle | Eqs. (18)–(24) | [`Papers/arxiv_2602_02297/CorrespondencePrinciple.lean`](Papers/arxiv_2602_02297/CorrespondencePrinciple.lean) |
| Inertoviscous Fluid & Harmonic Trap (Kelvin Solid) | Eqs. (25)–(34), Figs. 2–4 | [`Papers/arxiv_2602_02297/ViscousAndKelvinModels.lean`](Papers/arxiv_2602_02297/ViscousAndKelvinModels.lean) |
| Maxwell Fluid & Jeffreys Fluid | Eqs. (35)–(51), Figs. 1, 5–7 | [`Papers/arxiv_2602_02297/MaxwellAndJeffreysModels.lean`](Papers/arxiv_2602_02297/MaxwellAndJeffreysModels.lean) |
| Subdiffusive Material (Scott Blair Springpot) | Eqs. (52)–(62), Figs. 8–9 | [`Papers/arxiv_2602_02297/SubdiffusiveModel.lean`](Papers/arxiv_2602_02297/SubdiffusiveModel.lean) |
| Dense Viscous Fluid with Hydrodynamic Memory | Eqs. (63)–(72), Figs. 10–11 | [`Papers/arxiv_2602_02297/HydrodynamicMemoryModel.lean`](Papers/arxiv_2602_02297/HydrodynamicMemoryModel.lean) |
| Formalization Notes Counterexamples & Non-Vacuity Witnesses | Eqs. (13), (15), (17), (41), Fig. 11 caption & all models | [`Papers/arxiv_2602_02297/ErrataVerification.lean`](Papers/arxiv_2602_02297/ErrataVerification.lean) |
| Top-level Umbrella Export | All sections | [`Papers/arxiv_2602_02297.lean`](Papers/arxiv_2602_02297/) |
