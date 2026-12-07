# RAPRAL v1.0: Ray-Tracing and Line-by-Line Hypersonic Air Radiation (`arXiv:2604.11856v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical models, kinetic systems, spectral
coefficients, and ray-tracing radiative transfer algorithms from **RAPRAL v1.0**
(`arXiv:2604.11856v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Yuzhe Zhang,
Qizhen Hong, Xiaoyong Wang, and Quanhua Sun, *"RAPRAL v1.0: RAdiation Prediction using RAy tracing
and Line-by-line methods for hypersonic air flows"*, `arXiv:2604.11856v1`
(`template.tex`). All counterexamples and amended formulations below
are mechanically checked in Lean 4.

### 1. Hemispherical Radiative Heat-Flux Quadrature Weight (`Section 2.2.3, Eqs. (66)–(67)`)

- **Source location**: `arXiv:2604.11856v1`, Section 2.2.3, Eqs. (66)–(67)
  (`template.tex`, lines 926–938).
- **Source Statement**: Eq. (66) defines the hemispherical wall radiative heat flux at target point
  $O$ by
  $$S(O) = \int_0^{2\pi} \int_0^{\pi/2} S^{\varphi,\theta}(O) \sin\varphi \cos\varphi \, \mathrm{d}\varphi \, \mathrm{d}\theta,$$
  and Eq. (67) discretizes this integral over an angular partition $\{(\varphi_p, \theta_t)\}$ of
  $[0, \pi/2] \times [0, 2\pi]$ with $0 = \varphi_1 < \dots < \varphi_{N_{\varphi,\max}} = \pi/2$
  and $0 = \theta_1 < \dots < \theta_{N_{\theta,\max}} = 2\pi$ as
  $$S(O) = \sum_{t=1}^{N_{\theta,\max}-1} \sum_{p=1}^{N_{\varphi,\max}-1} \frac{1}{4}\left(S^{\varphi_p,\theta_t} + S^{\varphi_{p+1},\theta_t} + S^{\varphi_p,\theta_{t+1}} + S^{\varphi_{p+1},\theta_{t+1}}\right)\left(\cos\varphi_{p+1} - \cos\varphi_p\right)\left(\theta_{t+1} - \theta_t\right).$$
- **Note**: Integrating $\sin\varphi \cos\varphi$ over $[\varphi_p, \varphi_{p+1}]$ yields
  $$\int_{\varphi_p}^{\varphi_{p+1}} \sin\varphi \cos\varphi \, \mathrm{d}\varphi = \frac{1}{2}\left(\sin^2\varphi_{p+1} - \sin^2\varphi_p\right) = \frac{1}{2}\left(\cos^2\varphi_p - \cos^2\varphi_{p+1}\right) > 0.$$
  Eq. (67) omits the $\cos\varphi$ projection factor and reverses the sign of the antiderivative of
  $\sin\varphi$, replacing $\frac{1}{2}(\sin^2\varphi_{p+1} - \sin^2\varphi_p)$ with
  $(\cos\varphi_{p+1} - \cos\varphi_p) < 0$. Across $[0, \pi/2]$, the polar weights telescope to
  $\cos(\pi/2) - \cos(0) = -1$ instead of $\frac{1}{2}(\sin^2(\pi/2) - \sin^2(0)) = \frac{1}{2}$.
  Consequently, for any strictly positive isotropic directional intensity $S^{\varphi,\theta}(O) = I_0 > 0$ on any partition of $[0, \pi/2] \times [0, 2\pi]$, Eq. (66) equals $\pi I_0 > 0$, whereas Eq. (67) evaluates to $-2\pi I_0 < 0$.
- **Lean Counterexample & Repair** (`Papers.arxiv_2604_11856.RadiativeTransfer`):
  - `paperDiscreteHemisphericalFlux_const` proves that on every `IsHemisphericalPartition G` with
    constant intensity `I₀`, `paperDiscreteHemisphericalFlux G = -2 * Real.pi * I₀`.
  - `paperDiscreteHemisphericalFlux_counterexample` and `paperDiscreteHemisphericalFlux_counterexample_4x4`
    provide concrete valid partitions (`uniformHemisphericalGrid nPhi nTheta I₀` and
    `uniformHemisphericalGrid 4 4 1`) where `0 < continuousHemisphericalFlux (fun _ _ => I₀)`
    (`= Real.pi * I₀`) while `paperDiscreteHemisphericalFlux G < 0`.
  - `repairedDiscreteHemisphericalFlux` uses the exact polar weight
    `(1 / 2) * (Real.sin (G.phi p.succ) ^ 2 - Real.sin (G.phi p.castSucc) ^ 2)`, and
    `repairedDiscreteHemisphericalFlux_weight_nonneg`, `repairedDiscreteHemisphericalFlux_nonneg`, and
    `repairedDiscreteHemisphericalFlux_const_eq_continuous` prove nonnegativity of every cell weight
    and exact agreement `repairedDiscreteHemisphericalFlux G = continuousHemisphericalFlux (fun _ _ => I₀)`
    for every valid hemispherical partition.

### 2. Transposed Emission Weights in Piecewise-Linear Segment Marching (`Section 2.2.3, Eqs. (61)–(63)`)

- **Source location**: `arXiv:2604.11856v1`, Section 2.2.3, Eqs. (61)–(63) and Eq. (65)
  (`template.tex`, lines 895–912 and 918–923).
- **Source Statement**: Evaluating the exact RTE integral over $[s_i, s_{i+1}]$ with constant
  absorption $\kappa_{\lambda,i}$ and linear emission $j_\lambda(s) = j_{\lambda,i} + \frac{j_{\lambda,i+1} - j_{\lambda,i}}{\Delta s}(s - s_i)$ gives Eq. (61):
  $$j_{\lambda,i}\frac{1 - e^{-\kappa_{\lambda,i}\Delta s}}{\kappa_{\lambda,i}} + (j_{\lambda,i+1} - j_{\lambda,i})\left(\frac{1}{\kappa_{\lambda,i}} - \frac{1 - e^{-\kappa_{\lambda,i}\Delta s}}{\kappa_{\lambda,i}^2\Delta s}\right).$$
  Eq. (62) writes the segment update as
  $$I_{\lambda,i+1} = I_{\lambda,i} e^{-\Delta\tau_{\lambda,i}} + \alpha_{\lambda,i} j_{\lambda,i} + \beta_{\lambda,i} j_{\lambda,i+1},$$
  where Eq. (63) defines
  $$\alpha_{\lambda,i} = \frac{1}{\kappa_{\lambda,i}}\left(1 - \frac{1 - e^{-\Delta\tau_{\lambda,i}}}{\Delta\tau_{\lambda,i}}\right), \qquad \beta_{\lambda,i} = \frac{1}{\kappa_{\lambda,i}}\left(\frac{1 - e^{-\Delta\tau_{\lambda,i}}}{\Delta\tau_{\lambda,i}} - e^{-\Delta\tau_{\lambda,i}}\right).$$
- **Note**: Collecting terms in $j_{\lambda,i}$ and $j_{\lambda,i+1}$ from Eq. (61) with
  $\Delta\tau_{\lambda,i} = \kappa_{\lambda,i}\Delta s$ yields
  $$\frac{1}{\kappa_{\lambda,i}}\left(\frac{1 - e^{-\Delta\tau_{\lambda,i}}}{\Delta\tau_{\lambda,i}} - e^{-\Delta\tau_{\lambda,i}}\right) j_{\lambda,i} + \frac{1}{\kappa_{\lambda,i}}\left(1 - \frac{1 - e^{-\Delta\tau_{\lambda,i}}}{\Delta\tau_{\lambda,i}}\right) j_{\lambda,i+1} = \beta_{\lambda,i} j_{\lambda,i} + \alpha_{\lambda,i} j_{\lambda,i+1}.$$
  Eq. (62) interchanges $\alpha_{\lambda,i}$ and $\beta_{\lambda,i}$ (and likewise in the optically
  thin formula Eq. (65)). Physically, as $\Delta\tau_{\lambda,i} \to \infty$, $\alpha_{\lambda,i} \to 1/\kappa_{\lambda,i}$ and $\beta_{\lambda,i} \to 0$, so the downstream intensity $I_{\lambda,i+1}$ must approach the downstream source function $j_{\lambda,i+1}/\kappa_{\lambda,i}$ rather than the upstream value $j_{\lambda,i}/\kappa_{\lambda,i}$.
- **Lean Counterexample & Repair** (`Papers.arxiv_2604_11856.RadiativeTransfer`):
  - `rteIntensity_linear_eq_marchRaySegment` proves via the Fundamental Theorem of Calculus that
    the exact integrating-factor RTE solution equals `marchRaySegment seg iIn := iIn * Real.exp (-localOpticalThickness seg) + segmentBeta seg * seg.jStart + segmentAlpha seg * seg.jEnd`.
  - `paperMarchRaySegment_counterexample` proves that on the valid ray segment
    `{ sStart := 0, sEnd := 1, kappa := 1, jStart := 1, jEnd := 0 }` with `iIn = 0`, the swapped
    update `paperMarchRaySegment seg 0` (`= e^{-1}`) is strictly unequal to `rteIntensity` (`= 1 - 2e^{-1}`).

### 3. Mixed SI/CGS Unit Prefactor in the Saha–Boltzmann Relation (`Section 2.1, Eq. (3)`)

- **Source location**: `arXiv:2604.11856v1`, Section 2.1, Eq. (3)
  (`template.tex`, lines 152–157; repeated in Section 2.2.1,
  Eqs. (38), (39), and (43), lines 504–506, 512–517, and 557–559).
- **Source Statement**: Eq. (3) expresses the atomic Saha–Boltzmann number density as
  $$N_i^{\mathrm{S-B}} = 1 \times 10^6 N_+ N_{e^-} \left(\frac{h^2}{2\pi m \times 10^{-3} k T_{ee}}\right)^{1.5} \frac{g_i \exp\left(\frac{-hc(E_i - E_{\mathrm{ionize}})}{k T_{ee}}\right)}{2 Q_+},$$
  stating that $N, N_+, N_{e^-}$ are in $\mathrm{cm}^{-3}$ and $m$ is in $\mathrm{g}$, while line 157
  specifies CGS values $k = 1.380 \times 10^{-16}\,\mathrm{g\cdot cm^2/s^2/K}$ and
  $h = 6.626 \times 10^{-27}\,\mathrm{g\cdot cm^2/s}$.
- **Note**: The conversion factors $10^6$ (converting $\mathrm{m}^{-3}$ to $\mathrm{cm}^{-3}$)
  and $m \times 10^{-3}$ (converting electron mass from $\mathrm{g}$ to $\mathrm{kg}$) correspond to
  evaluating the thermal de Broglie wavelength in SI units, where $h_{\mathrm{SI}} = 10^{-7} h_{\mathrm{CGS}}$ ($\mathrm{J\cdot s}$) and $k_{\mathrm{SI}} = 10^{-7} k_{\mathrm{CGS}}$ ($\mathrm{J/K}$). Substituting the stated CGS values $h_{\mathrm{CGS}}$ and $k_{\mathrm{CGS}}$ directly into Eq. (3) leaves the residual conversion factor $10^6 / (10^{-3})^{3/2} = 10^{21/2}$ uncancelled relative to the consistent CGS Saha–Boltzmann prefactor $N_+ N_{e^-} (h^2 / (2\pi m k T_{ee}))^{1.5}$.
- **Lean Verification** (`Papers.arxiv_2604_11856.Populations`):
  - `sahaBoltzmann_si_cgs_conversion` proves that for any positive `C : RadiationConstants` (including `cgsConstants`) and `0 < tElec`, evaluating `1e6 * thermalDeBroglieVolume` with SI constants `(1e-7 * C.h, 1e-7 * C.kB)` equals the exact CGS prefactor `(C.h ^ 2 / (2 * Real.pi * C.me * C.kB * tElec)) ^ (3 / 2)`, whereas evaluating `1e6 * thermalDeBroglieVolume C tElec` directly with CGS constants multiplies the exact prefactor by `(10 : ℝ) ^ (21 / 2)`.

## Source & Attribution

- **Title**: *RAPRAL v1.0: RAdiation Prediction using RAy tracing and Line-by-line methods for hypersonic air flows*
- **Author(s)**: Yuzhe Zhang, Qizhen Hong, Xiaoyong Wang, Quanhua Sun
- **Copyright**: Copyright © 2026 Yuzhe Zhang, Qizhen Hong, Xiaoyong Wang, Quanhua Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11856 (`arXiv:2604.11856v1`); arXiv physics.flu-dyn (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Coverage**: Covers the complete mathematical formulation in Sections 1 and 2 of `arXiv:2604.11856v1`, including Martin's stagnation-point radiative heating correlation, atomic and molecular Boltzmann and Saha–Boltzmann distributions, nuclear-spin line alternation, the 7-mechanism collisional-radiative master equation and quasi-steady-state (QSS) matrix system with M-matrix inverse-positivity and unique solvability, the steady-state radiative transfer equation (RTE) on $S^2$, Planck's blackbody law, atomic bound–bound, bound–free, and Peach free–free emission/absorption, Doppler/natural/Stark/resonance/Van der Waals broadening half-widths and Whiting's Voigt profile, molecular bound–bound Einstein coefficients, Dunham rovibrational energies and Hönl–London rotational line-strength factors across Hund's cases `(a)`, `(b)`, and `(a → b)`, 3D Fibonacci sphere line-of-sight generation on $\mathbb{R}^3$, the integrating-factor RTE solution via the Fundamental Theorem of Calculus, Johnston–Mazaheri piecewise-linear emission segment marching with its optically thin cubic Taylor remainder bound, and hemispherical radiative heat-flux quadrature.
- **Boundary of Formalization**: Section 3 of `arXiv:2604.11856v1` reports numerical comparisons between the C++ RAPRAL code, the SPARK solver, and Fire II flight calorimeter experiments using external spectroscopic databases (NIST, TOPbase, Gilmore et al., Chauveau et al., Liang et al., and Peach). Those empirical CFD/flight benchmark plots are not formal mathematical theorems; however, the paper's air radiator band parameters, CGS constants, Peach free–free fits for N and O, atomic nitrogen line-broadening state, and two-level nitrogen collisional-radiative parameters are instantiated and verified in the Lean modules.
- **Source Discrepancies**: Three formal discrepancies in `arXiv:2604.11856v1` are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2604_11856.lean`](Papers/arxiv_2604_11856/) | Root Umbrella | Public re-export of all six submodules |
| [`Defs.lean`](Papers/arxiv_2604_11856/Defs.lean) | Sections 1, 2.1–2.2, 3.1 | CGS constants, Martin correlation (`Eq. 1`), atomic/molecular quantum classifications, `N2+` and `NO` Dunham constants, 8 air band systems (`Table 8`), CR rate record, Peach N/O fits (`Table 3`), line-broadening state, ray segments, and hemispherical angular partitions |
| [`Populations.lean`](Papers/arxiv_2604_11856/Populations.lean) | Section 2.1 (`Eqs. 2–5`, `Table 2`) | Electronic Boltzmann weights and normalization, Saha–Boltzmann populations, internal Boltzmann ratio, mass-action law, SI/CGS prefactor conversion, nuclear-spin line alternation (`L_alter`) sum rule and `N2+`/`O2`/`NO` values, and coupled rovibrational partition functions |
| [`CollisionalRadiative.lean`](Papers/arxiv_2604_11856/CollisionalRadiative.lean) | Section 2.1 (`Eqs. 6–23`) | Modified Arrhenius kinetics, detailed-balance rates (excitation, dissociation, ionization, charge exchange), VUV/UV-Vis escape factors, 7-process CR master equation, ground-state closure, QSS matrix `R n = b`, strict column diagonal dominance, M-matrix inverse-positivity, unique solvability, and two-level N instantiation |
| [`AtomicSpectra.lean`](Papers/arxiv_2604_11856/AtomicSpectra.lean) | Sections 2.2, 2.2.1 (`Eqs. 24–44`, `Table 3`) | Scattering RTE on `Quadrature.UnitSphere 2` and LTE reduction, Planck blackbody function, atomic B-B emission/absorption, Doppler/natural/Stark/resonance/Van der Waals HWHMs, Whiting Voigt profile (pure limits, HWHM bounds, center maximum, positivity), and B-F / Peach F-F continuum spectra |
| [`MolecularSpectra.lean`](Papers/arxiv_2604_11856/MolecularSpectra.lean) | Section 2.2.2 (`Eqs. 45–53`, `Tables 4–7`) | Molecular B-B emission and Einstein `A` coefficients, Dunham vibrational energies, Hund's cases `(a)`, `(b)`, and `(a → b)` doublet/triplet rotational energies and multiplet sums, and Hönl–London factors with nonnegativity and 12-branch sum rules (`∑ b, S_b = 2(2J_u + 1)`) |
| [`RadiativeTransfer.lean`](Papers/arxiv_2604_11856/RadiativeTransfer.lean) | Section 2.2.3 (`Eqs. 54–67`) | 3D Fibonacci sphere unit directions on `EuclideanSpace ℝ (Fin 3)`, optical thickness, integrating-factor RTE ODE derivation, Johnston–Mazaheri linear-emission marching equivalence, optically thin cubic remainder bound (`≤ Δτ^3 / 24`), and hemispherical heat-flux quadrature counterexample and repair |
