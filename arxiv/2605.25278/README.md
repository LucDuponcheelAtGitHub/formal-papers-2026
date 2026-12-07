# Exact Variance and Fano Factor for Arbitrary Level Crossings in Stationary Gaussian Processes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Shivang Rawat, Flaviano Morone, David J. Heeger, and Stefano Martiniani,
*Exact Variance and Fano Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*
(`arXiv:2605.25278v1`, May 2026).

## Source & Attribution

- **Title**: *Exact Variance and Fano Factor for Arbitrary Level Crossings in Stationary Gaussian Processes*
- **Author(s)**: Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani
- **Copyright**: Copyright © 2026 Shivang Rawat, Flaviano Morone, David J. Heeger, Stefano Martiniani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.25278 (`arXiv:2605.25278v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, main theorems, appendices, and application models from
`arXiv:2605.25278v1` are formalized inside `namespace Papers.arxiv_2605_25278` with zero
`sorry`s and **under standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound` — no
custom axioms or external axiomatized theorems).

## Module Overview

Entry point: [`Papers/arxiv_2605_25278.lean`](Papers/arxiv_2605_25278/) re-exports all 11 modules below.

| Module | Source sections / results | Main contents |
| :--- | :--- | :--- |
| [`GaussianIntegrals.lean`](Papers/arxiv_2605_25278/GaussianIntegrals.lean) | Appendix G (Theorems G.2, G.4, Corollaries G.3, G.5, Lemmas G.6–G.11) | Closed-form asymmetric bivariate Gaussian & Owen's `T` integrals, `u = 0` `arctan` reductions, and uniform crossing moment bounds |
| [`SpectralRepresentation.lean`](Papers/arxiv_2605_25278/SpectralRepresentation.lean) | Section 1, Appendices A–B (Eqs. (5), (8)) | `IsStationaryCenteredGaussianProcess`, Bochner cosine spectral representation, `-r''(0) > 0`, and `covMatP` / `covMatQ` |
| [`CovarianceDiagonalization.lean`](Papers/arxiv_2605_25278/CovarianceDiagonalization.lean) | Sections 1–2, Appendices B, G (Theorem G.1, Eq. (4), Piterbarg condition) | `corrAlpha`/`corrBeta` positivity for `t ≠ 0` (`t = 0` counterexample), `orthoBlockMat` diagonalization, completing the square, Geman/Piterbarg criteria |
| [`Applications.lean`](Papers/arxiv_2605_25278/Applications.lean) | Section 3, Appendix F (Wiener–Khinchin inversion, Eq. (4)) | Wiener–Khinchin cosine inversion, PSD kernel validity, `C²` reflection `g \|t\|`, local Geman bounds, damped exponential Fourier transforms |
| [`VarianceIntegrability.lean`](Papers/arxiv_2605_25278/VarianceIntegrability.lean) | Section 2, Appendices B–C (Eqs. (17), (24)) | `integrandUpcrossing`, `integrandCrossing`, `fanoUpcrossing`, `fanoCrossing`, rotated `π / 4` Kac–Rice bridge, Geman `[a, b]²` integrability |
| [`VarianceAsymptotics.lean`](Papers/arxiv_2605_25278/VarianceAsymptotics.lean) | Appendices A–C (Eqs. (9)–(10)) | Symmetric triangle Fubini identity, linear tail bounds under `r, r', r'' → 0`, global `L¹(0, ∞)` integrability, pure-DCT Cesàro convergence |
| [`SmoothRealization.lean`](Papers/arxiv_2605_25278/SmoothRealization.lean) | Sections 1, 3 (Sections 3.1–3.3) | `jointJetKernel` positivity from PSDs & mixtures, local Lipschitz `r''`, genuine `C¹`-path realizations via Kolmogorov continuity |
| [`MainTheorem.lean`](Papers/arxiv_2605_25278/MainTheorem.lean) | Sections 1–2 (Theorems 2.1–2.2, Corollary 2.3) | Level-sign parity, Kac–Rice means, exact finite-time variances (`Ioc`/`Icc`), long-time `Var/T` and Fano limits, `C¹` witness |
| [`ZeroLevelAndScaling.lean`](Papers/arxiv_2605_25278/ZeroLevelAndScaling.lean) | Appendices D–E (Zero-level formulae, Steinberg–Leadbetter, Dimensionality) | `u = 0` `arctan` formulas for mean, finite/long-time variance & Fano factor, and `r(t) = σ² g(t / τ)` scaling & `τ`-invariance |
| [`SDHOApplication.lean`](Papers/arxiv_2605_25278/SDHOApplication.lean) | Section 3.1, Appendix F (Eqs. (27)–(30)) | State-space PSD derivation, `ζ = 0` boundary disproof, Fourier inversion & `C¹`-path processes for underdamped/critical/overdamped SDHO, `ζ`-independent Rice rates |
| [`FilteredAndRQApplications.lean`](Papers/arxiv_2605_25278/FilteredAndRQApplications.lean) | Sections 3.2–3.3 (Eqs. (31)–(33), Fig. 6) | OU-noise ACF, `κ = 1` continuous limit & SDHO equivalence; RQ Gamma–Gaussian mixture, `C¹`-path processes, Piterbarg `1 < α` iff, `α = 3 / 4` pure-DCT Fano limit, `α → ∞`, `τ`-invariance |

### Shared Kac–Rice Modules

- [`PaperLib/Probability/KacRiceOneDim/LevelBulinskaya.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/KacRiceOneDim/LevelBulinskaya.lean)
- [`PaperLib/Probability/KacRiceOneDim/LevelFirstMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/KacRiceOneDim/LevelFirstMoment.lean)
- [`PaperLib/Probability/KacRiceOneDim/LevelSecondDensity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/KacRiceOneDim/LevelSecondDensity.lean)
- [`PaperLib/Probability/KacRiceOneDim/LevelSeparatedMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/KacRiceOneDim/LevelSeparatedMoment.lean)
- [`PaperLib/Probability/KacRiceOneDim/LevelSecondMoment.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/KacRiceOneDim/LevelSecondMoment.lean)

## Verification

Build the paper entry point, verify module boundaries, check axioms, and run linters with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2605_25278
lake exe axioms --module Papers.arxiv_2605_25278
```

## Formalization Notes

### Architectural & Scope Notes

- **General `C¹` arbitrary-level Kac–Rice foundations**: the general one-dimensional arbitrary-level
  Bulinskaya, first-moment, separated/second-density, and second-moment Kac–Rice formulas for
  non-stationary `C¹`-path Gaussian processes are factored into reusable modules under
  [`PaperLib/Probability/KacRiceOneDim/`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Probability/KacRiceOneDim/)
  (`LevelBulinskaya`, `LevelFirstMoment`, `LevelSecondDensity`, `LevelSeparatedMoment`,
  `LevelSecondMoment`).
- **Genuine `C¹`-path realizations**: every main theorem and application regime (the squared-exponential
  benchmark, all three SDHO damping regimes, the OU-filtered mean-reverting process including critical
  `κ = 1`, and the rational quadratic process for all `α > 0`) is inhabited by a non-trivial
  `C¹`-sample-path stationary centered Gaussian process constructed via `gaussianProcessLaw` on
  `ℝ × Bool` and Kolmogorov continuity (`SmoothRealization.lean`).
- **Removable singularity at `κ = 1` (Section 3.2, Eq. (32))**: the closed-form
  expression `ouNoiseACF` has an indeterminate `0 / 0` form at `κ = 1`; the continuous extension
  as `κ → 1` is proved to equal `ouNoiseCriticalACF` (`tendsto_ouNoiseACF_at_one`) and mapped to the
  critically damped SDHO (`ouNoiseCriticalACF_eq_sdhoCriticalACF`, `exists_ouNoiseCritical_process`).
- **Rational quadratic regime `α = 3 / 4` (Section 3.3, Fig. 6)**: we prove the sharp equivalence
  `isPiterbargIntegrable_rqACF_iff : IsPiterbargIntegrable (rqACF σ τ α) ↔ 1 < α`, showing that
  the Fig. 6 parameter `α = 3 / 4` falls outside Piterbarg's sufficient moment condition, while proving
  unconditional `L¹` Fano-factor convergence for all `1 / 2 < α` (including `α = 3 / 4`) via pure
  dominated convergence (`exists_rq_process_fano_of_half_lt`, `exists_rq_process_fano_three_quarters`).
- **Non-theorem content**: empirical Monte Carlo comparisons, heatmap/landscape figures, and
  open research directions in Section 4 are narrative/numerical illustrations rather than formal
  mathematical theorems; the exact analytical expressions underlying all plotted quantities are
  proved.

### Boundary Statement Adjustments

The two boundary discrepancies below were identified during formalization (`t ≥ 0` vs. `t > 0`, and
`ζ ≥ 0` vs. `ζ > 0`); both counterexamples and the sharp repaired theorems are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream theorems hold
in full.

#### 1. Strict Positivity of `α(t)` and `β(t)` at `t = 0`

- **Source location**: Appendix G, Theorem G.1 of `arXiv:2605.25278v1`.
- **Source statement**: asserts that for all `t ≥ 0`,
  `-(r(t) + r(0)) / (2 (p(t)² + (q(t) - q₀)(r(t) + r(0)))) > 0` and
  `-(r(0) - r(t)) / (2 (p(t)² + (q(t) + q₀)(r(t) - r(0)))) > 0`, and its proof asserts
  `r₀ - r(t) > 0` for all `t ≥ 0`.
- **Adjustment**: at `t = 0`, stationarity and `C²` regularity imply `r'(0) = 0`, `r(0) - r₀ = 0`,
  and `q(0) - q₀ = 0`. Consequently, `r₀ - r(0) = 0` (violating `r₀ - r > 0`), and both
  denominators vanish identically (`0`), so neither expression is positive at `t = 0`.
- **Formal verification & repair**
  ([`CovarianceDiagonalization.lean`](Papers/arxiv_2605_25278/CovarianceDiagonalization.lean)):
  - `Papers.arxiv_2605_25278.corrAlpha_and_corrBeta_at_zero` proves under all standing
    hypotheses that at `t = 0` both denominators vanish (`= 0`) and `corrAlpha r 0 = 0`,
    `corrBeta r 0 = 0`.
  - `Papers.arxiv_2605_25278.positivity_of_correlation_term` and
    `Papers.arxiv_2605_25278.positivity_of_correlation_term_of_pos` establish strict positivity
    `0 < corrAlpha r t` and `0 < corrBeta r t` (and strictly negative denominators) for all
    `t ≠ 0` and in particular all `t > 0`, which suffices for the open integration intervals
    `(0, T]` and `(0, ∞)` in all downstream theorems.

#### 2. Undamped Boundary `ζ = 0` in the Stochastic Damped Harmonic Oscillator

- **Source location**: Section 3.1, Eq. (27) and Appendix F (state-space matrices and power spectral
  density) of `arXiv:2605.25278v1`.
- **Source statement**: specifies the damping ratio range as `ζ ≥ 0` and states that the
  stationary position `x(t)` is a zero-mean Gaussian process with variance `r_x(0) = ϑ / ω₀²`
  in all damping regimes via the power spectral density `S_x(ω)` (Appendix F) and
  Wiener–Khinchin inversion.
- **Adjustment**: at `ζ = 0`, the fluctuation–dissipation noise amplitude `√(4 ζ ω₀ ϑ)` vanishes,
  making the diffusion matrix `L = 0` and the power spectral density `S_x(ω) = 0` everywhere away
  from `±ω₀` (and `0` pointwise under the Appendix F formula). Thus the Wiener–Khinchin inverse Fourier
  integral is identically zero (`0 ≠ ϑ / ω₀²` whenever `ω₀ > 0` and `ϑ > 0`), so no stationary
  oscillator with variance `ϑ / ω₀²` arises from the SDE at `ζ = 0`.
- **Formal verification & repair** ([`SDHOApplication.lean`](Papers/arxiv_2605_25278/SDHOApplication.lean)):
  - `Papers.arxiv_2605_25278.sdhoPSD_zeta_zero` proves that at `ζ = 0`,
    `sdhoNoiseMat ω₀ 0 temp = 0`, `sdhoPSD ω₀ 0 temp ω = 0` for all `ω`, the Wiener–Khinchin
    inverse cosine integral vanishes for all `t`, and `0 ≠ temp / ω₀ ^ 2` for `ω₀ > 0`,
    `temp > 0`.
  - All stationary SDHO results (`sdhoUnderdampedACF_*` for `0 < ζ < 1`, `sdhoCriticalACF_*`
    for `ζ = 1`, `sdhoOverdampedACF_*` for `1 < ζ`, and `sdho_rice_rate_eq`) hold in full under
    `ζ > 0`.
