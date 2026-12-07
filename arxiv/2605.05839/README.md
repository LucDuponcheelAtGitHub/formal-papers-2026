# Lean 4 Formalization of `arXiv:2605.05839`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All main results of the paper (Theorem 1 and Lemmas 1–7, together with the Section 1–4 well-posedness, generalized Fourier cone representation, Littlewood–Paley decomposition, and smoothness/PDE results) are formalized faithfully as stated without substantive adjustments.

## Source & Attribution

- **Title**: *Asymptotic properties of solutions to the characteristic problem for the ultrahyperbolic equation*
- **Author(s)**: Maxim N. Demchenko
- **Copyright**: Copyright © 2026 Maxim N. Demchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05839 (`arXiv:2605.05839v1`); arXiv math.AP (May 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of all definitions, constructions, lemmas, and theorems in Maxim N. Demchenko's paper *Asymptotic properties of solutions to the characteristic problem for the ultrahyperbolic equation* (`char-asymp-engout.tex`, `arXiv:2605.05839v1`).

Every result is proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized megatheorems and no conditional conjecture hypotheses.

- **Well-posedness & $L^2$ conservation (Section 1)**: Distributional characteristic problem $(\partial^2_{ts} + \Delta_{\overline{x}} - \Delta_{\overline{y}}) v = 0$, $v|_{t=0} = v_0$ in $C(\mathbb{R}, L^2(\mathbb{R}^{N+1}))$ ($N = d + n$, $d, n \ge 1$), existence (`CharProblemExistence`), uniqueness and conservation $\|v(t)\|_{L^2} = \|v_0\|_{L^2}$ (`CharProblemUniqueness`).
- **Generalized Fourier cone representation (Section 3)**: Tempered distribution $U_{v_0}$ under $x_0 = t + s$, $y_0 = t - s$, critical null-slice inversion, and $\varepsilon$-slab convergence to the surface-measure representation $\langle \widehat{U_{v_0}}, \varphi \rangle = \int_{\mathcal{C}} (a \varphi)(\xi, \eta)\,dS_{\xi,\eta}$ (`GeneralizedFourierCone`, `ConeSliceFourier`, `ConeFourierRepresentation`).
- **Littlewood–Paley cone decomposition, smoothness, and PDE (Section 4)**: Smooth dyadic partition of unity $\{\chi_j\}_{j \in \mathbb{Z}}$ on $\mathbb{R}^{N+2} \setminus \{0\}$, rescaled cone oscillatory integrals $I^\beta_j(x, y)$, termwise differentiation, $C^\infty$ smoothness and $(\Delta_x - \Delta_y) u = 0$ outside $\{x_0 + y_0 = 0\}$, and identification $u(x, y) = v(t, s, \overline{x}, \overline{y})$ (`LittlewoodPaleyCone`, `SmoothnessAndId`).
- **Geometric, non-stationary, and stationary cone estimates (Sections 5–7)**: Non-stationarity of $\Phi$ on $\mathcal{C}$ (Lemma 1), radial derivative and $k$-jet bounds (Lemmas 2–3), non-stationary decay on neighborhoods of $\mathcal{C}_1$, $\mathcal{C}_0$, and smooth cone points (Lemmas 4–6), stationary-phase expansion along $(\pm r\theta, \pm r\omega)$ (Lemma 7), and partition-of-unity summation yielding the locally uniform $\tau^{-N/2} F^\beta(\theta, \omega, p)$ asymptotic with $O(\tau^{-(N+1)/2})$ remainder (`ConeGeometryAndPolar` through `ConePartition`, `MainTheorem`).
- **Non-vacuity & non-vanishing witness**: Constructive verification (`theorem1_nonempty_nonvanishing_witness`) for every $d, n \ge 1$ producing nonzero Schwartz data $v_0$ and transversal $(\theta, \omega)$ with $F^0(\theta, \omega, 0) \ne 0$ and $u(\tau\theta, \tau\omega) \ne 0$ for all sufficiently large $\tau$.

## Module Map

| Module | Paper Section / Results | Key Declarations |
| --- | --- | --- |
| [`Coords.lean`](Papers/arxiv_2605_05839/Coords.lean) | §§1–2 (Eqs. (2.1), (2.3), (2.4)) | `InitSpace`, `CharSpacetime`, `Spacetime`, `charToSpacetime`, `charHyperplane`, `charRay`, `multiPartialDeriv`, `jetMaxNorm`, `symbolPoly` |
| [`Defs.lean`](Papers/arxiv_2605_05839/Defs.lean) | §§1–4, 6 (Eqs. (1.1), (1.2), (3.4), (4.1)) | `IsCharProblemSolution`, `initFourier`, `asymptoticProfile`, `coneC`, `coneC0`, `coneC1`, `stationaryRays`, `coneMeasure`, `dyadicConeIntegral` |
| [`CharCoordinates.lean`](Papers/arxiv_2605_05839/CharCoordinates.lean) | §§1–2 ($x_0 = t + s$, $y_0 = t - s$) | `charToSpacetimeCLE`, `measurePreserving_charToSpacetime`, `integral_spacetime_eq_two_mul_char`, `ae_initS_ne_zero` |
| [`CharProblemPairing.lean`](Papers/arxiv_2605_05839/CharProblemPairing.lean) | §1 (Eqs. (1.1), (1.2)) | `charMultiplier`, `charProblemSol`, `norm_charProblemSol`, `curveCharDist` |
| [`CharProblemExistence.lean`](Papers/arxiv_2605_05839/CharProblemExistence.lean) | §1 (existence) | `isCharProblemSolution_charProblemSol` |
| [`CharProblemUniqueness.lean`](Papers/arxiv_2605_05839/CharProblemUniqueness.lean) | §1 (uniqueness & $L^2$ conservation) | `eq_charProblemSol_of_isCharProblemSolution`, `norm_isCharProblemSolution` |
| [`ConeGeometryAndPolar.lean`](Papers/arxiv_2605_05839/ConeGeometryAndPolar.lean) | §5 (Lemmas 1–2; Eqs. (5.3)–(5.5)) | `lemma1_dPhi_on_coneC_ne_zero`, `integral_coneMeasure_eq`, `lemma2_iteratedDeriv_dyadicAmp_coneParam_le` |
| [`AuxiliaryEstimates.lean`](Papers/arxiv_2605_05839/AuxiliaryEstimates.lean) | §§5–6 (Lemma 3; Eqs. (5.9), (5.10), (6.11)) | `jetMaxNorm_mul_le`, `lemma3_jetMaxNorm_dyadicAmp_le`, `jetMaxNorm_shiftedDyadicAmp_le_of_compact` |
| [`ConeChart.lean`](Papers/arxiv_2605_05839/ConeChart.lean) | §6 (Lambert chart & tangential IBP) | `coneChart`, `cutoffRayIntegral_eq_integral_paramQ`, `norm_oscillatory_le_integral_transposeVecFieldOp` |
| [`NonstationaryConeC1.lean`](Papers/arxiv_2605_05839/NonstationaryConeC1.lean) | §6 (Lemma 4; Eq. (6.1)) | `lemma4_coneC1_nonstationary_cover` |
| [`NonstationaryConeSmooth.lean`](Papers/arxiv_2605_05839/NonstationaryConeSmooth.lean) | §6 (Lemmas 5–6; Eq. (6.1)) | `lemma5_coneC0_nonstationary_cover`, `lemma6_coneSmooth_nonstationary_cover` |
| [`StationaryCover.lean`](Papers/arxiv_2605_05839/StationaryCover.lean) | §6 (Lemma 7; Eqs. (6.19)–(6.20)) | `lemma7_stationary_pos`, `lemma7_stationary_neg`, `lemma7_stationary_cover` |
| [`ConePartition.lean`](Papers/arxiv_2605_05839/ConePartition.lean) | §7 (Eqs. (7.1), (7.6), (7.7), (7.8)) | `exists_conePartition_of_unity`, `dyadicConeIntegral_ray_asymptotic`, `dyadicConeIntegral_series_uniform_bound_on_compact` |
| [`GeneralizedFourierCone.lean`](Papers/arxiv_2605_05839/GeneralizedFourierCone.lean) | §3 (tempered lift & slice equivalences) | `charSolTemperedDist`, `coneAmp_integrable_coneMeasure`, `measurePreserving_coneSliceEquiv` |
| [`ConeSliceFourier.lean`](Papers/arxiv_2605_05839/ConeSliceFourier.lean) | §3 (critical null-slice identity) | `muStar`, `generalizedFourier_charSolTemperedDist_eq_pi_mul_muStar` |
| [`ConeFourierRepresentation.lean`](Papers/arxiv_2605_05839/ConeFourierRepresentation.lean) | §3 (Eqs. (3.1), (3.4)) | `generalizedFourier_charSolTemperedDist` |
| [`LittlewoodPaleyCone.lean`](Papers/arxiv_2605_05839/LittlewoodPaleyCone.lean) | §4 (Eqs. (4.1)–(4.6)) | `exists_isDyadicCutoff`, `dyadicConeSeries`, `distMultiPartialDeriv_charSolTemperedDist_eq_integral` |
| [`SmoothnessAndId.lean`](Papers/arxiv_2605_05839/SmoothnessAndId.lean) | §§2, 4, 7 (Eqs. (2.1), (2.2), (4.4), (4.5)) | `uSmooth`, `contDiffOn_uSmooth`, `ultrahyperbolic_uSmooth_eq_zero`, `uSmooth_eq_charProblemSol`, `eq_uSmooth_of_continuousOn` |
| [`MainTheorem.lean`](Papers/arxiv_2605_05839/MainTheorem.lean) | §§1–2, 7 (Theorem 1; Eq. (2.8)) | `ultrahyperbolic_char_asymptotics`, `ultrahyperbolic_char_asymptotics_of_continuousOn`, `characteristic_problem_well_posed_asymptotics`, `theorem1_nonempty_nonvanishing_witness` |

## Shared Supporting Modules

Reusable paper-independent stationary-phase infrastructure developed in support of this formalization is placed in `PaperLib.Analysis.Microlocal`:

- `PaperLib.Analysis.Microlocal.QuadraticStationaryPhase`: split-signature Fresnel--Fourier dual formula and $O(\lambda^{-(N+1)/2})$ remainder estimate.
- `PaperLib.Analysis.Microlocal.SphereStationaryPhase`: Lambert azimuthal sphere-cap coordinates and stationary-phase asymptotics on $S(F_-) \times S(F_+)$.
