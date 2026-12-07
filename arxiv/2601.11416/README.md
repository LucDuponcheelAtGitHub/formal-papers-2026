# Wigner Picture of Partially Coherent Accelerating Beams (`arXiv:2601.11416v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three local sign and prefactor typographical discrepancies identified during the Lean 4 formalization of S. A. Ponomarenko and M. Hajati, *Wigner picture of partially coherent accelerating beams* (`Wigner_picture_of_partially_coherent_accelerating_beams.tex`, `arXiv:2601.11416v1`). Each discrepancy is locally repaired so that all equations and downstream results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and each literal printed identity is shown not to hold as stated by a formal counterexample theorem.

### 1. Eq. (4) (, `Wigner_picture_of_partially_coherent_accelerating_beams.tex:73`, `arXiv:2601.11416v1`)

- **Printed formula**:
  $$e^{-iz\hat{k}^2/2} = e^{iz^3/6}\,e^{izx}\,e^{-i\hat{k}z^2/2}\,e^{-iz\hat{H}(k,x)}, \qquad \hat{H} = \hat{k}^2/2 + \hat{x}.$$
- **Amended formula**:
  $$e^{-iz\hat{k}^2/2} = e^{-iz^3/3}\,e^{izx}\,e^{-i\hat{k}z^2/2}\,e^{-iz\hat{H}(k,x)}.$$
- **Explanation**: On Schwartz space, the Stark propagator satisfies
  $$(e^{-iz\hat{H}} u)(x) = e^{-i(z x + z^3/6)} (e^{-iz\hat{k}^2/2} u)(x + z^2/2).$$
  Translating by $z^2/2$ via $e^{-i\hat{k}z^2/2}$ shifts $x \mapsto x - z^2/2$, transforming the prefactor into $e^{-i(z x - z^3/2 + z^3/6)} = e^{-izx + iz^3/3}$. Canceling this factor requires $e^{-iz^3/3}\,e^{izx}$ rather than $e^{iz^3/6}\,e^{izx}$.
- **Formalization references** (`Papers/arxiv_2601_11416/StarkFactorization.lean`):
  - Counterexample disproving the printed $e^{iz^3/6}$ factor for every nonzero $f \in L^2(\mathbb{R}, \mathbb{C})$ at $z = 1$: `Papers.arxiv_2601_11416.literal_eq4_factorization_false` and standing-hypothesis non-vacuity witness `Papers.arxiv_2601_11416.exists_nonzero_lp_for_literal_eq4`.
  - Repaired factorization theorems on $L^2(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}(\mathbb{R}, \mathbb{C})$: `Papers.arxiv_2601_11416.paraxialPropagator_eq_factorization` and `Papers.arxiv_2601_11416.paraxialSchwartz_eq_factorization`.

### 2. Eq. (8) (, `Wigner_picture_of_partially_coherent_accelerating_beams.tex:89`, `arXiv:2601.11416v1`)

- **Printed formula**:
  $$\Psi_{\varepsilon}(x,z) = e^{iz^3/6}\,e^{izx}\,e^{-i\varepsilon z}\,\Psi_{\varepsilon}(x - z^2/2, 0).$$
- **Amended formula**:
  $$\Psi_{\varepsilon}(x,z) = e^{-iz^3/3}\,e^{izx}\,e^{-i\varepsilon z}\,\Psi_{\varepsilon}(x - z^2/2, 0).$$
- **Explanation**: Carrying the cubic phase typo from Eq. (4) into the evolution of the Airy eigenmode $\Psi_{\varepsilon}(x,0) = \mathrm{Ai}[2^{1/3}(x - \varepsilon)]$ causes the printed expression to fail the paraxial Schrödinger equation $i\partial_z \Psi = -\tfrac{1}{2}\partial_x^2 \Psi$ (differing by a residual $-\tfrac{3}{2} z^2 \Psi_{\varepsilon}$). Replacing $e^{iz^3/6}$ with $e^{-iz^3/3}$ makes $\Psi_{\varepsilon}(x,z)$ satisfy Eq. (1) identically for all $\varepsilon, x, z \in \mathbb{R}$.
- **Formalization references** (`Papers/arxiv_2601_11416/AcceleratingModes.lean`):
  - Counterexample refuting the printed $e^{iz^3/6}$ Airy beam (`Papers.arxiv_2601_11416.literalAiryBeam`) at $(\varepsilon, x, z) = (0, 1/2, 1)$: `Papers.arxiv_2601_11416.literal_airyBeam_paraxial_pde_false`.
  - Repaired propagating Airy beam and PDE verification: `Papers.arxiv_2601_11416.airyBeam` and `Papers.arxiv_2601_11416.airyBeam_paraxial_pde`.

### 3. Eq. (14) (, `Wigner_picture_of_partially_coherent_accelerating_beams.tex:117`, `arXiv:2601.11416v1`)

- **Printed formula**:
  $$\mathcal{W}_{\mathrm{Ai}}(X - z^2/2 - \varepsilon, k - z) = 2^{-1/3}\,\mathrm{Ai}(2X + k^2 - 2kz - 2\varepsilon).$$
- **Amended formula**:
  $$\mathcal{W}_{\mathrm{Ai}}(X - z^2/2 - \varepsilon, k - z) = 2^{1/3}\,\mathrm{Ai}(2X + k^2 - 2kz - 2\varepsilon).$$
- **Explanation**: Under the Wigner transform definition of Eq. (11), $\mathcal{W}(X,k,z) = \int \Psi_\varepsilon^*(X - x/2, z)\Psi_\varepsilon(X + x/2, z) e^{-ikx}\,\mathrm{d}x$ with $\Psi_\varepsilon(x,0) = \mathrm{Ai}[2^{1/3}(x-\varepsilon)]$, substituting $t = 2^{-2/3} x$ introduces a Jacobian factor $2^{2/3}$ multiplying the canonical Airy auto-Wigner integral $2^{-1/3}\mathrm{Ai}(2X + k^2 - 2kz - 2\varepsilon)$, giving an overall prefactor $2^{2/3} \cdot 2^{-1/3} = 2^{1/3}$. This also reconciles Eq. (14) with the $X$-marginal integral in Eq. (18): $\int_{-\infty}^{\infty} 2^{1/3}\mathrm{Ai}(2X + k^2)\,\mathrm{d}X = \tfrac{1}{2}\cdot 2^{1/3} = 2^{-2/3}$.
- **Formalization references** (`Papers/arxiv_2601_11416/WignerPicture.lean`):
  - Counterexample refuting the printed $2^{-1/3}$ prefactor (`Papers.arxiv_2601_11416.literalAiryBeamWigner`) at $(\varepsilon, X, k, z) = (0, 0, 0, 0)$: `Papers.arxiv_2601_11416.literal_eq14_airyWigner_false`.
  - Repaired coherent Airy WDF definition and exact Wigner integral theorem: `Papers.arxiv_2601_11416.airyBeamWigner` and `Papers.arxiv_2601_11416.wdf_airyBeam_eq`.

*Note on Eq. (21)* (, lines 150–155): Eq. (21) is stated up to proportionality ($\propto$) and thus requires no correction; evaluating the convolution integral of Eqs. (13), (14), and (20) yields the exact proportionality prefactor $2^{1/3}$ (`Papers.arxiv_2601_11416.gaussianIdealWigner` and `Papers.arxiv_2601_11416.accelWigner_gaussianNoiseSpectrum_eq`).

## Source & Attribution

- **Title**: *Wigner picture of partially coherent accelerating beams*
- **Author(s)**: Sergey A. Ponomarenko, Morteza Hajati
- **Copyright**: Copyright © 2026 Sergey A. Ponomarenko, Morteza Hajati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11416 (`arXiv:2601.11416v1`); arXiv physics.optics (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization establishes every mathematical equation, operator identity, Wigner integral representation, asymptotic limit, and qualitative phase-space property in `Wigner_picture_of_partially_coherent_accelerating_beams.tex` (`arXiv:2601.11416v1`) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external or custom axioms.

Three local sign/scaling typographical discrepancies in Eqs. (4), (8), and (14) of the source preprint are shown not to hold as stated by formal counterexamples and repaired to their exact mathematical forms; see `## Formalization Notes` for full details. Figures 1–3 (`Fig1.png`, `Fig2.png`, `Fig3.pdf`) are numerical plots illustrating Eqs. (19)–(21), whose analytical claims (parabolic acceleration and momentum drift, shrinkage of the negative-Wigner region, oscillatory/peak suppression with decreasing coherence $\xi_c$, total power conservation, and small-$a$ cutoff robustness) are formally proved.

## Module Map

- [`Papers/arxiv_2601_11416.lean`](Papers/arxiv_2601_11416/) — root umbrella re-exporting all eight paper modules in `namespace Papers.arxiv_2601_11416`.
- [`ParaxialEvolution.lean`](Papers/arxiv_2601_11416/ParaxialEvolution.lean) — paraxial Schrödinger propagator $\exp(-i z \hat{k}^2 / 2)$ on $L^2(\mathbb{R}, \mathbb{C})$ and $\mathcal{S}(\mathbb{R}, \mathbb{C})$, translation, and modulation (Eqs. 1–3).
- [`StarkFactorization.lean`](Papers/arxiv_2601_11416/StarkFactorization.lean) — Stark/linear-potential evolution $\exp(-i z \hat{H})$, repaired Eq. (4) operator factorization, and Case-1 disproof of $e^{i z^3 / 6}$ (Eqs. 4–5).
- [`AcceleratingModes.lean`](Papers/arxiv_2601_11416/AcceleratingModes.lean) — Airy eigenfunctions $\Psi_\varepsilon(x, 0)$, repaired propagating Airy beams $\Psi_\varepsilon(x, z)$, and Case-1 disproof of $e^{i z^3 / 6}$ (Eqs. 6–8).
- [`WignerPicture.lean`](Papers/arxiv_2601_11416/WignerPicture.lean) — statistical operator $\hat{W}(z)$, continuous and discrete cross-spectral densities, WDF bridge to `TauCeti.Symbol.wignerTau (1 / 2)`, free-space shear, repaired Airy WDF $2^{1/3}\mathrm{Ai}(2X + k^2)$, and Case-1 disproof of $2^{-1/3}$ (Eqs. 9–12, 14, 16).
- [`FinitePowerWigner.lean`](Papers/arxiv_2601_11416/FinitePowerWigner.lean) — general accelerating WDF $\mathcal{W}$, discrete pseudo-mode WDF series, finite-power WDF evolution $\mathcal{W}_{\mathrm{FP}}$, improper momentum marginal $2^{-2/3} f_a(k)$, and spatial intensity marginal $I(X, z)$ (Eqs. 13, 15–19).
- [`GaussianNoiseBeam.lean`](Papers/arxiv_2601_11416/GaussianNoiseBeam.lean) — Gaussian noise spectrum $p(\varepsilon)$, closed-form Gaussian accelerating WDF $\mathcal{W}_G$, coherent limit $\xi_c \to \infty$, and parabolic acceleration with uniform momentum drift (Eqs. 20–21).
- [`CoherenceSuppression.lean`](Papers/arxiv_2601_11416/CoherenceSuppression.lean) — negative-Wigner locus shrinkage and bounded-window evacuation, oscillatory exponential damping $\exp(-1/(3\xi_c^3))$, and uniform $O(\sqrt{\xi_c})$ peak suppression (Eq. 21, Figs. 1–2).
- [`GaussianBeamCutoff.lean`](Papers/arxiv_2601_11416/GaussianBeamCutoff.lean) — exact $L^1$ spatial and momentum marginals, $z$- and $\xi_c$-independent total power conservation, Gaussian cutoff $f_a(k) = e^{-a^2 k^2}$, and small-$a$ cutoff-shape insensitivity (Eqs. 18–21, Figs. 1–3).

Reusable paper-independent Airy integral foundations developed for this formalization reside in `PaperLib.Analysis.SpecialFunctions.AiryLaplace` and `PaperLib.Analysis.SpecialFunctions.AiryWigner`.

## Source-to-Lean Correspondence

| Source Reference | Mathematical Content | Lean Declarations (`Papers.arxiv_2601_11416.*`) |
|:--- |:--- |:--- |
| Eqs. (1)–(3) (, , ll. 59–69) | Paraxial Schrödinger PDE and free-space propagator $e^{-iz\hat{k}^2/2}$ | `paraxialPropagator`, `paraxialSchwartz`, `hasDerivAt_paraxialSchwartz`, `paraxialSchwartz_pde`, `paraxialSchwartz_toLp` |
| Eq. (4) (, l. 73) | Stark factorization (repaired cubic phase $e^{-iz^3/3}$; literal $e^{iz^3/6}$ refuted) | `paraxialPropagator_eq_factorization`, `paraxialSchwartz_eq_factorization`, `literal_eq4_factorization_false`, `exists_nonzero_lp_for_literal_eq4` |
| Eq. (5) (l. 77) | Stark Hamiltonian $\hat{H} = \hat{k}^2/2 + \hat{x}$ and evolution $e^{-iz\hat{H}}$ | `linHamPropagator`, `linHamPropagator_zero`, `linHamPropagator_add`, `linHamSchwartz`, `linHamSchwartz_pde` |
| Eqs. (6)–(7) (, ll. 81–86) | Airy eigenfunctions $\Psi_\varepsilon(x,0) = \mathrm{Ai}[2^{1/3}(x-\varepsilon)]$ | `airyEigenfunction`, `airyEigenfunction_ode` |
| Eq. (8) (, l. 89) | Propagating Airy beams (repaired $e^{-iz^3/3}$; literal $e^{iz^3/6}$ refuted) | `airyBeam`, `normSq_airyBeam`, `airyBeam_paraxial_pde`, `literalAiryBeam`, `literal_airyBeam_paraxial_pde_false` |
| Eqs. (9)–(10) (, ll. 95–101) | Statistical operator $\hat{W}(z)$, continuous CSD, and discrete pseudo-mode series | `statOpPairing`, `statOpPairing_eq_integral_braKet`, `measureCSD`, `accelCSD`, `discreteCSD`, `accelCSD_eq_measureCSD`, `discreteCSD_eq_measureCSD` |
| Eqs. (11)–(12) (ll. 105–110) | Wigner distribution function and center-of-mass/difference coordinates | `comCoord`, `diffCoord`, `wdfOfCSD`, `wdfOfPure_eq_wignerTau`, `im_wdfOfPure_eq_zero` |
| Eq. (13) (, l. 113) | Superposition WDF of general & discrete accelerating beams | `accelWigner`, `wdf_accelCSD_eq`, `im_wdf_accelCSD_eq_zero`, `wdf_discreteCSD_eq` |
| Eq. (14) (, l. 117) | Coherent Airy WDF (repaired prefactor $2^{1/3}$; literal $2^{-1/3}$ refuted) | `airyBeamWigner`, `wdf_airyBeam_eq`, `literalAiryBeamWigner`, `literal_eq14_airyWigner_false` |
| Eqs. (15)–(17) (, , , ll. 123–132) | Phase-space shear $\mathcal{W}(X,k,z) = \mathcal{W}(X-kz,k,0)$ and finite-power law $\mathcal{W}_{\mathrm{FP}} = f_a(k)\mathcal{W}$ | `wdfOfSchwartz_paraxialSchwartz`, `accelWigner_shear`, `finitePowerWigner`, `finitePowerWigner_zero`, `finitePowerWigner_eq_shear` |
| Eqs. (18)–(19) (, ll. 137–142) | Momentum marginal $J(k,z) \propto f_a(k)$ and intensity marginal $I(X,z)$ | `tendsto_momentumMarginal_airyBeamWigner`, `tendsto_momentumMarginal_finitePowerWigner`, `intensityMarginal`, `integrable_finitePowerWigner_k`, `integral_gaussianBeamWigner_x`, `integral_intensityMarginal_gaussianNoiseSpectrum` |
| Eqs. (20)–(21) (, , ll. 146–155) | Gaussian noise spectrum $p(\varepsilon)$, closed-form $\mathcal{W}_G$ (exact prefactor $2^{1/3}$), $\xi_c \to \infty$ coherent limit, and parabolic drift | `gaussianNoiseSpectrum`, `integral_gaussianNoiseSpectrum`, `integral_sq_mul_gaussianNoiseSpectrum`, `gaussianIdealWigner`, `gaussianBeamWigner`, `accelWigner_gaussianNoiseSpectrum_eq`, `wdf_accelCSD_gaussianNoiseSpectrum_eq`, `finitePowerWigner_gaussianNoiseSpectrum_eq`, `tendsto_integral_gaussianNoiseSpectrum_mul_atTop`, `tendsto_gaussianIdealWigner_atTop`, `tendsto_gaussianBeamWigner_atTop`, `gaussianIdealWigner_parabolic_shift`, `gaussianIdealWigner_shear`, `gaussianBeamWigner_shear` |
| Figs. 1–3 & ll. 156–184 | Negative-locus shrinkage, peak suppression, $L^1$ power conservation, and small-$a$ cutoff robustness | `gaussianIdealWigner_lt_zero_iff`, `negBoundingRegion`, `gaussianIdealWigner_neg_locus_subset`, `negBoundingRegion_ssubset`, `exists_gaussianIdealWigner_lt_zero`, `gaussianIdealWigner_pos_on_box_of_small_coherence`, `abs_gaussianIdealWigner_le_exp_oscillatory`, `exists_abs_gaussianIdealWigner_le_sqrt`, `exists_abs_gaussianIdealWigner_le`, `integrable_gaussianIdealWigner_k`, `integral_gaussianIdealWigner_k_parabolic_shift`, `gaussianCutoff`, `integral_intensityMarginal_gaussianCutoff`, `tendstoUniformlyOn_gaussianBeamWigner`, `tendstoUniformlyOn_gaussianBeamWigner_gaussianCutoff`, `tendsto_intensityMarginal_cutoff`, `tendsto_intensityMarginal_gaussianCutoff` |

## Numerical Figures (Figs. 1–3)

- `Fig1.png` and `Fig2.png` display numerical heatmaps of `W_G(X, k, z)` for Gaussian cutoff `f_a(k) = exp(-a^2 k^2)` with `a = 0.1` at distances `z = 0, 1, 2, 4` for coherence parameters `\xi_c = 4` and `\xi_c = 1`, illustrating parabolic translation `(X, k) \mapsto (X + z^2 / 2, k + z)`, suppression of oscillatory negative fringes, and peak amplitude reduction as `\xi_c` decreases.
- `Fig3.pdf` plots numerical intensity profiles `I(X, z)` at `z = 0, 2, 4` for `a = 0.1` comparing `\xi_c = 10` (left, pronounced left-tail oscillations) and `\xi_c = 2` (right, smoothed nearly monotonic tail) along the accelerating trajectory `X = z^2 / 2`.
