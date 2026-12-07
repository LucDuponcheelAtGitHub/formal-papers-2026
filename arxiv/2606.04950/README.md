# Lean 4 Formalization: The Tricomi Equation in the Hyperbolic Half Plane under Additive Space-Time Gaussian White Noise Perturbation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Enrico Bernardi and Alberto Lanconelli, *The Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise perturbation* (`arXiv:2606.04950`, submitted 2026-06-03), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source manuscript: Enrico Bernardi and Alberto Lanconelli, *The Tricomi equation in the hyperbolic
half plane under additive space-time Gaussian White Noise perturbation*, `arXiv:2606.04950`
(submitted 2026-06-03), compiled TeX source `Additive_Tricomi.tex`.

During the Lean 4 formalization in `Papers/arxiv_2606_04950/`, two normalization and indexing
discrepancies in the manuscript were identified, verified via formal counterexamples, and
corrected in the main theorem statements.

### 1. Unnormalized Fourier transform scaling on unit-$L^2(\mathbb{R})$ Hermite functions

- **Location**: `Additive_Tricomi.tex`, Section 1 (lines 194, 282,
  292, 305), Section 2 (lines 352, 356, 391), Section 3 (lines 440–450), and Section 4 (line 953).
- **Note**: The manuscript adopts the unnormalized spatial Fourier transform
  $$\widehat{f}(\xi) = \int_{\mathbb{R}} e^{-i\xi x} f(x)\, dx$$
  (Section 1, line 194) with inversion formula
  $$f(x) = \frac{1}{2\pi} \int_{\mathbb{R}} e^{ix\xi} \widehat{f}(\xi)\, d\xi$$
  (line 241), while normalizing the Hermite functions $\{\varphi_n\}$ to have unit $L^2(\mathbb{R})$
  norm, $\int_{\mathbb{R}} \varphi_m(\xi)\varphi_n(\xi)\, d\xi = \delta_{mn}$ (Section 2,
  line 371). Under these conventions, the Fourier eigenfunction identity carries a factor of
  $\sqrt{2\pi}$,
  $$\widehat{\varphi}_n(\xi) = \sqrt{2\pi}\,(-i)^n \varphi_n(\xi),$$
  rather than $\widehat{\varphi}_n(\xi) = (-i)^n \varphi_n(\xi)$ (Section 2, line 352).
- **Consequences and repair**:
  - Substituting $\widehat{h}$ into the Fourier inversion formula cancels $\sqrt{2\pi}$ against
    $2\pi$, yielding the mode prefactor $(2\pi)^{-1/2}(-i)^n$ instead of $(2\pi)^{-1}(-i)^n$
    (Section 1, line 282; Section 2, line 356).
  - Squaring the mode coefficients scales the second moment, variance, spatial covariance, and
    temporal-increment second-moment integrals on $(0, \infty)$ by $\frac{1}{\pi}$ rather than
    $\frac{1}{2\pi^2}$ (Section 1, lines 292 and 305; Section 3, lines 440–450; Section 4,
    line 953).
  - The spatial correlation ratio $r_t(h) = \mathrm{cov}(U(t, x+h), U(t, x)) / \mathbb{V}[U(t, x)]$
    and small-lag cusp slope $\alpha_t$ in Corollary 1.2 (Section 1, lines 309–318) are
    unaffected because the normalization constant cancels between numerator and denominator.
- **Formal Lean 4 verification**:
  - `Papers.arxiv_2606_04950.not_spatialFourier_hermiteFunction_eq_unscaled`
    (`Papers/arxiv_2606_04950/AiryPropagator.lean`) disproves
    $\widehat{\varphi}_n(\xi) = (-i)^n \varphi_n(\xi)$ for every $n \in \mathbb{N}$.
  - `Papers.arxiv_2606_04950.tricomi_pde_residual_literal_prefactor_ne` and
    `Papers.arxiv_2606_04950.not_isClassicalTricomiSolution_tricomiModeCoeffLiteral_zero`
    (`Papers/arxiv_2606_04950/HermitePropagator.lean`) show that the literal $(2\pi)^{-1}$
    prefactor leaves a nonzero PDE residual and does not solve the deterministic Tricomi Cauchy
    problem.
  - `Papers.arxiv_2606_04950.variance_tricomiMildSolutionLiteral_ne` and
    `Papers.arxiv_2606_04950.not_isTricomiMildSolution_tricomiMildSolutionLiteral`
    (`Papers/arxiv_2606_04950/MildSolution.lean`) show that the literal $(2\pi)^{-1}$ series
    solves the rescaled-noise equation driven by $(2\pi)^{-1/2} W$ and fails
    `IsTricomiMildSolution` for unit space-time Gaussian white noise.

### 2. Hermite basis index range ($n \ge 1$ vs. $n \ge 0$)

- **Location**: `Additive_Tricomi.tex`, Section 1 (lines 248, 254,
  270, 278), Section 2 (lines 343, 352, 371), and Section 3 (line 438).
- **Note**: The manuscript indexes the Hermite functions $\{\varphi_n\}$ over $n \ge 1$
  (Section 1, line 254; Section 2, lines 352 and 371) alongside the full $L^2(\mathbb{R})$
  Parseval identity $\sum \bigl|\int_{\mathbb{R}} f(\xi)\varphi_n(\xi)\, d\xi\bigr|^2 =
  \int_{\mathbb{R}} |f(\xi)|^2\, d\xi$ (Section 2, line 371). Omitting the ground-state mode
  $n = 0$, namely $\varphi_0(\xi) = \pi^{-1/4} e^{-\xi^2 / 2}$, omits a one-dimensional subspace
  of $L^2(\mathbb{R})$ and violates Parseval completeness.
- **Formalization**: Indexing the orthonormal Hermite basis over $n \in \mathbb{N}$ ($n \ge 0$) restores
  $L^2(\mathbb{R})$ completeness and the Parseval identity.
- **Formal Lean 4 verification**:
  - `Papers.arxiv_2606_04950.not_parseval_hermiteFunction_Ici_one`
    (`Papers/arxiv_2606_04950/GaussianSeries.lean`) exhibits an explicit unit-norm
    $L^2(\mathbb{R})$ function ($\varphi_0$) for which the $n \ge 1$ Parseval sum vanishes while
    $\int_{\mathbb{R}} |\varphi_0(\xi)|^2\, d\xi = 1$.

## Source & Attribution

- **Title**: *The Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise perturbation*
- **Author(s)**: Enrico Bernardi, Alberto Lanconelli
- **Copyright**: Copyright © 2026 Enrico Bernardi, Alberto Lanconelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04950 (`arXiv:2606.04950v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization covers all analytical and probabilistic definitions, intermediate estimates, lemmas, theorems, and corollaries in `Additive_Tricomi.tex` under **standard Lean axioms**:

1. **Deterministic Tricomi Propagator & Classical Uniqueness (`AiryPropagator.lean`, `HermitePropagator.lean`)**:
   - Constructs the Airy Fourier propagator $C(t, s, \rho)$ for $\rho \ge 0$, proves smoothness on $\mathbb{R}^3$, verifies the homogeneous Airy ODE $\partial_{tt} C = -\rho^2 t C$ with diagonal initial data $C(t, t, \rho) = 0$ and $\partial_t C(t, s, \rho)|_{s=t} = 1$, and establishes the frequency-space Duhamel formula.
   - Proves unconditional classical uniqueness (`eq_of_isClassicalTricomiSolution`) on $[0, \infty) \times \mathbb{R}$ via characteristic-cone energy estimates, and constructs finite-rank classical solutions $U_N(t, x)$ for arbitrary smooth half-line orthonormal bases (instantiated by the Laguerre functions $\psi_m(t) = (-1)^m e^{-t/2} L_m(t)$).
2. **Existence, Uniqueness & Moments of the Mild Solution (`GaussianSeries.lean`, `MildSolution.lean`)**:
   - Constructs an infinite product Gaussian probability space witness (`stdGaussianArraySpace`, `stdGaussianArrayMeasure`, `stdGaussianArrayCoord`), establishes $L^2(\mathbb{P})$ and $\mathbb{P}$-almost sure convergence of double Gaussian series via the Khinchin–Kolmogorov one-series theorem, and proves existence, $\mathbb{P}$-a.e. uniqueness, joint Gaussianity, zero mean, exact second moment/variance, and spatial covariance (`Theorem 1.1`).
3. **Spatial Stationarity & Small-Lag Correlation Asymptotics (`AiryAsymptotics.lean`, `SpatialAsymptotics.lean`, `Corollaries.lean`)**:
   - Derives negative-axis oscillatory expansions for $\mathrm{Ai}(-x)$ and $\mathrm{Bi}(-x)$ with quantitative $O(x^{-3/2})$ remainder bounds, proves the high-frequency energy kernel limit $\rho^2 K_t(\rho) \to 1$ as $\rho \to +\infty$ (`Lemma 3.1` and `Remark 3.2`), establishes the small-lag correlation expansion $r_t(h) = 1 - \alpha_t |h| + o(|h|)$ with $\alpha_t = \frac{\pi}{2 \int_0^\infty K_t(\rho)\, d\rho} > 0$, and constructs a continuous (locally $\gamma$-Hölder for $\gamma < 1/2$) spatial modification for every $t > 0$ (`Corollary 1.2`).
4. **Temporal Increment Estimates & Hölder Regularity (`AiryAsymptotics.lean`, `TemporalEstimates.lean`, `Corollaries.lean`)**:
   - Proves global negative-axis Airy amplitude and derivative bounds via $J_{\pm 1/3}$ and $J_{\pm 2/3}$ Bessel representations, derives the linear horizon bound $\mathbb{E}[(U(t, x) - U(s, x))^2] \le C_T |t - s|$ on $[0, T]$ (`Section 4`), and constructs a continuous Gaussian modification with sample paths locally $\gamma$-Hölder of every order $\gamma < 1/2$ (`Corollary 1.3`).

### Statement Discrepancies & Illustrative Figures

- Two minor normalization/indexing discrepancies in `Additive_Tricomi.tex` are formally disproved and repaired in the codebase (see `## Formalization Notes` for full details):
  1. Under the paper's unnormalized spatial Fourier transform $\widehat{f}(\xi) = \int_{\mathbb{R}} e^{-i\xi x} f(x)\, dx$, the unit-$L^2(\mathbb{R})$ Hermite functions satisfy $\widehat{\varphi}_n(\xi) = \sqrt{2\pi}(-i)^n \varphi_n(\xi)$, giving mode prefactor $(2\pi)^{-1/2}(-i)^n$ rather than $(2\pi)^{-1}(-i)^n$ and variance/covariance scaling $\frac{1}{\pi}$ rather than $\frac{1}{2\pi^2}$ on $(0, \infty)$ (the correlation ratio $r_t(h)$ and cusp slope $\alpha_t$ are unaffected).
  2. The Hermite orthonormal basis $\{\varphi_n\}$ is indexed over $n \in \mathbb{N}$ ($n \ge 0$) rather than $n \ge 1$ so that the ground-state mode $\varphi_0$ is included for $L^2(\mathbb{R})$ Parseval completeness.
- Illustrative plots of $x \mapsto \mathrm{Ai}(-x)$ and $x \mapsto \mathrm{Bi}(-x)$ (`Figure 1` in `Additive_Tricomi.tex`) are non-theorem figures and are replaced by rigorous negative-axis bounds and asymptotic theorems in `AiryAsymptotics.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2606_04950.lean`](Papers/arxiv_2606_04950/) | Root export importing all eight paper modules |
| [`AiryPropagator.lean`](Papers/arxiv_2606_04950/AiryPropagator.lean) | Propagator $C(t, s, \rho)$, frequency Duhamel solution, unnormalized Hermite Fourier law, and classical Tricomi uniqueness |
| [`HermitePropagator.lean`](Papers/arxiv_2606_04950/HermitePropagator.lean) | Global negative-axis Airy bounds, real Hermite mode propagators, finite-rank classical solutions, and Laguerre temporal basis |
| [`AiryAsymptotics.lean`](Papers/arxiv_2606_04950/AiryAsymptotics.lean) | Negative-axis Airy oscillatory expansions, $O(x^{-3/2})$ remainder bounds, $J_{\pm 2/3}$ derivative formulas, and half-line bounds |
| [`GaussianSeries.lean`](Papers/arxiv_2606_04950/GaussianSeries.lean) | Standard Gaussian double arrays, smooth half-line orthonormal bases, double Gaussian series convergence, and Kolmogorov continuity bridges |
| [`MildSolution.lean`](Papers/arxiv_2606_04950/MildSolution.lean) | Mild random-field solution existence, $\mathbb{P}$-a.e. uniqueness, Gaussianity, variance/covariance formulas (`Theorem 1.1`), and literal-prefactor counterexample |
| [`SpatialAsymptotics.lean`](Papers/arxiv_2606_04950/SpatialAsymptotics.lean) | Energy kernel $K_t(\rho)$ asymptotics (`Lemma 3.1`, `Remark 3.2`) and small-lag correlation expansion $r_t(h) = 1 - \alpha_t |h| + o(|h|)$ |
| [`TemporalEstimates.lean`](Papers/arxiv_2606_04950/TemporalEstimates.lean) | Frequency-time propagator increment bounds establishing $I_1 + I_2 \le C_T |t - s|$ on $[0, T]$ |
| [`Corollaries.lean`](Papers/arxiv_2606_04950/Corollaries.lean) | Second-order spatial stationarity and continuous spatial modification (`Corollary 1.2`), temporal $\gamma$-Hölder regularity (`Corollary 1.3`), and joint canonical witness |

## Source-to-Lean Correspondence

| Source Reference (`Additive_Tricomi.tex`) | Lean Declaration(s) in `Papers.arxiv_2606_04950` |
|:--- |:--- |
| Eq. `(1.5)`–`(1.9)`, deterministic Tricomi problem & propagator $C(t, s, \rho)$ | `tricomiPropagator`, `tricomiFreqSolution`, `IsClassicalTricomiSolution`, `eq_of_isClassicalTricomiSolution` |
| Eq. `(1.10)`–`(1.13)`, white-noise expansion & finite-rank approximations $U_N$ | `IsStdGaussianArray`, `IsSmoothHalfLineONB`, `laguerreHalfLineBasis`, `tricomiApproxNoise`, `tricomiApproxSolution`, `IsTricomiMildSolution` |
| **Theorem 1.1**, mild solution existence, uniqueness, Gaussianity, $L^2(\mathbb{P})$ & a.s. convergence, and second moment | `tricomiMildSolution`, `isTricomiMildSolution_tricomiMildSolution`, `eq_ae_tricomiMildSolution_of_isTricomiMildSolution`, `isGaussianProcess_tricomiMildSolution`, `tendsto_eLpNorm_tricomiApproxSolution`, `ae_tendsto_tricomiApproxSolution`, `variance_tricomiMildSolution` |
| **Corollary 1.2**, spatial second-order stationarity, correlation expansion $r_t(h) = 1 - \alpha_t |h| + o(|h|)$, and continuous spatial modification | `covariance_tricomiMildSolution_eq_kernel`, `covariance_tricomiMildSolution_shift`, `corr_tricomiMildSolution_eq`, `isLittleO_corr_tricomiMildSolution_space`, `exists_continuousModification_tricomiMildSolution_space` |
| **Lemma 3.1** & **Remark 3.2**, high-frequency energy kernel limit $\rho^2 K_t(\rho) \to 1$ | `tricomiEnergyKernel`, `tendsto_sq_mul_tricomiEnergyKernel_atTop`, `isLittleO_tricomiEnergyKernel_sub_inv_sq_atTop` |
| **Corollary 1.3** & Section 4, temporal second-moment bound and continuous modification of Hölder order $< 1/2$ | `exists_temporalIncrementKernel_le`, `exists_integral_sq_sub_tricomiMildSolution_time_le`, `exists_integral_rpow_sub_tricomiMildSolution_time_le`, `exists_holderModification_tricomiMildSolution_time` |
