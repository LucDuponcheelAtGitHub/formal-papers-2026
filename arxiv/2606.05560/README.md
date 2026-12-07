# Wasserstein Exponential Smoothing for Distributional Time Series Forecasting (`arXiv:2606.05560v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, and Wilson Ye Chen, *Wasserstein Exponential Smoothing for Distributional Time Series Forecasting* (`arXiv:2606.05560v2`), conducted strictly inside `namespace Papers.arxiv_2606_05560` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, and Wilson Ye Chen, *Wasserstein Exponential Smoothing for Distributional Time Series Forecasting* (`arXiv:2606.05560v2`, `{main.tex,appendix.tex}`). Each entry is paired with a compiling counterexample on genuine domain carriers in [Errata.lean](Papers/arxiv_2606_05560/Errata.lean) and the corresponding faithful repair in the formalization.

---

### 1. Sign Discrepancy in Residual Autocovariance

- **Source location**: Section 4.1, Proposition 3 and Appendix C.3.
- **Published claim**: For $\theta \in (0, 1)$ and $t > s \ge 0$, prints
  $$\mathbb{E}\bigl[\langle U_t^\theta - V_{t+1},\, U_s^\theta - V_{s+1} \rangle_2\bigr] = (1 - \theta)^{t+s}\|U_0^\theta - U_0\|_2^2 + (\theta - \theta_*)^2(1 - \theta)^{t-s}m_s^\theta + \frac{\theta - \theta_*}{1 - \theta}(1 - \theta)^{t-s}\sigma_{s+1}^2.$$
- **Note**: Expanding $U_t^\theta - V_{t+1} = (1 - \theta)^t(U_0^\theta - U_0) + (\theta - \theta_*)G_t^\theta - F_{t+1}$ against $U_s^\theta - V_{s+1} = (1 - \theta)^s(U_0^\theta - U_0) + (\theta - \theta_*)G_s^\theta - F_{s+1}$ via martingale-difference orthogonality (Lemma 1) leaves the cross-term
  $$-(\theta - \theta_*)\mathbb{E}\bigl[\langle G_t^\theta, F_{s+1}\rangle_2\bigr] = -(\theta - \theta_*)(1 - \theta)^{t - (s+1)}\sigma_{s+1}^2 = -\frac{\theta - \theta_*}{1 - \theta}(1 - \theta)^{t-s}\sigma_{s+1}^2,$$
  so the last term enters with a minus sign (`-`), not `+`.
- **Counterexample in [Errata.lean](Papers/arxiv_2606_05560/Errata.lean)**: `erratum_residual_autocovariance_sign` evaluates the residual autocovariance on `stdShiftStandingAssumption` (`stdShiftMeasure`) with $\mu_0 = \mu_0^\theta = \mathrm{Normal}(0, 1)$, $\theta_* = 1/4$, $\theta = 3/4$, $s = 0$, $t = 1$, obtaining $-1/2$ whereas the printed formula evaluates to $+1/2$.
- **Formalization**: Formalized in `WesStandingAssumption.residual_autocovariance` ([PathProperties.lean](Papers/arxiv_2606_05560/PathProperties.lean)) with the exact `-` sign.

---

### 2. Leftover Cesàro-Limit Proof Prose in Appendices C.4.1 and C.4.3

- **Source location**: Appendix C.4.1 and Appendix C.4.3 (`appendix.tex`).
- **Context**: In `arXiv:2606.05560v2`, Assumption 1 (`main.tex`, Section 4) explicitly assumes $(1/T)\sum_{t=1}^T \sigma_t^2 \to \bar{\sigma}^2 > 0$, and Theorem 2 explicitly restricts optimization to a compact subset $\Omega \subset (0, 1)$ with $\theta_* \in \Omega$. However, leftover proof prose in Appendix C.4.1 and Appendix C.4.3 still claims that uniform boundedness $0 \le \sigma_t \le \bar{\sigma}$ alone implies Cesàro convergence $\frac{1}{T}\sum_{t=1}^T \sigma_t^2 \to C_\infty$ and $A_\infty(\theta) > 0$.
- **Note**: Uniform boundedness $0 \le \sigma_t \le \bar{\sigma}$ alone neither ensures convergence of the Cesàro averages $\frac{1}{T}\sum_{t=1}^T \sigma_t^2$ nor prevents $C_\infty = 0$ (in which case $A_\infty(\theta) = 0$ and $L_\infty(\theta) \equiv 0$ has no unique minimizer at $\theta_*$).
- **Witnesses in [Errata.lean](Papers/arxiv_2606_05560/Errata.lean)**:
  - `erratum_zero_variance_limit_not_pos`: the zero-variance Gaussian shift model ($\sigma_t = 0$) satisfies `WesStandingAssumption`, yet $C_\infty = 0$, $A_\infty(1/2) = 0$, and $L_\infty(1/2) = 0$.
  - `erratum_cesaro_variance_diverges`: the bounded sequence `alternatingDyadicBlockSeq` ($\sigma_t \in \{0, 1\}$ alternating on exponential base-4 intervals $[4^k, 4^{k+1})$) satisfies `WesStandingAssumption` via `gaussianShiftStandingAssumption`, yet its Cesàro variance averages oscillate infinitely often between $\ge 3/4$ and $\le 1/3$ and fail to converge.
- **Formalization**: Pass the Cesàro limit $C_\infty = \lim_{T\to\infty}\frac{1}{T}\sum_{t=1}^T \sigma_t^2$ explicitly in `WesStandingAssumption.tendstoInMeasure_wesPredictiveLoss` ([PointwiseConvergence.lean](Papers/arxiv_2606_05560/PointwiseConvergence.lean)) and `WesStandingAssumption.tendsto_measureReal_sup_wesPredictiveLoss` ([UniformConvergence.lean](Papers/arxiv_2606_05560/UniformConvergence.lean)), and assume $0 < C_\infty$ in `WesStandingAssumption.tendstoInMeasure_isMinimumWassersteinEstimator` ([Consistency.lean](Papers/arxiv_2606_05560/Consistency.lean)). Both hypotheses are verified unconditionally for the paper's benchmark models `stdShiftMeasure` ($C_\infty = 1$) and `simSineMeasure` ($C_\infty = \sigma_{\mathrm{Sine}}^2 \ge \frac{3}{200\pi^2} > 0$) in [Consistency.lean](Papers/arxiv_2606_05560/Consistency.lean).

---

### 3. Exponent and Derivative Sign Discrepancy in Limiting Continuity Proof

- **Source location**: Appendix C.5.3 (`appendix.tex`).
- **Published claim**: In bounding the Lipschitz constant of $\theta \mapsto f_T(\theta) := \frac{1}{T}\sum_{t=0}^{T-1} m_t^\theta$, writes $m_t^\theta = \sum_{i=1}^t (1 - \theta)^{t-i}\sigma_i^2$ (exponent $t - i$ instead of $2(t - i)$) and differentiates without the negative sign from $\frac{d}{d\theta}(1 - \theta)^k = -k(1 - \theta)^{k-1}$, printing $f_T'(\theta) = \frac{1}{T}\sum_{t=0}^{T-1}\sum_{i=1}^t (t - i)(1 - \theta)^{t-i-1}\sigma_i^2$.
- **Note**: By Lemma 4, $m_t^\theta = \mathbb{E}[\|G_t^\theta\|_2^2] = \sum_{i=1}^t (1 - \theta)^{2(t-i)}\sigma_i^2$, and its derivative with respect to $\theta \in (0, 1)$ is negative:
  $$f_T'(\theta) = -\frac{1}{T}\sum_{t=0}^{T-1}\sum_{i=1}^t 2(t - i)(1 - \theta)^{2(t - i) - 1}\sigma_i^2 \le 0.$$
- **Counterexample in [Errata.lean](Papers/arxiv_2606_05560/Errata.lean)**: `erratum_m_theta_exponent_and_deriv` verifies for constant $\sigma_i = 1$ and $\theta = 1/2$ that $m_2^{1/2} = 5/4 \ne 3/2$ and $\left.\frac{d}{d\theta}\right|_{\theta=1/2}\frac{1}{3}\sum_{t=0}^2 m_t^\theta = -1/3 < 0$, whereas the printed derivative expression evaluates to $+1/3$.
- **Formalization**: Formalized the true $2(t - i)$ exponent in `residualCumulativeSecondMoment` ([Moments.lean](Papers/arxiv_2606_05560/Moments.lean)) and proved the sharp equicontinuity bound for $\theta \mapsto \frac{1}{T}\sum_{t=0}^{T-1} m_t^\theta$ via $\sum_{j \ge 1} 2j(1 - \theta_0)^{2j-1} \le 2 / \theta_0^2$ in `cesaro_residualCumulativeSecondMoment_equicontinuous` ([UniformConvergence.lean](Papers/arxiv_2606_05560/UniformConvergence.lean)).

---

### 4. Simultaneous Pointwise Quantile Identity for Discontinuous Non-Decreasing Maps

- **Source location**: Section 3.5, Definition "Quantile Residual", and Appendix A.1.
- **Published claim**: States for the WES process quantile functions that $V_t(q) = \mathcal{E}_t(U_{t-1}(q))$ at each $q \in (0, 1)$, and defines the quantile residual by $F_t(q) := V_t(q) - U_{t-1}(q) = \mathcal{E}_t(U_{t-1}(q)) - U_{t-1}(q)$ for each $q \in (0, 1)$.
- **Note**: Because the definition of a random pushforward map (Section 3.4) requires only almost sure non-decreasing monotonicity without continuity, realizations $\mathcal{E}_t(\omega)$ can have jump discontinuities. At any fixed $q \in (0, 1)$, unbiasedness $\mathbb{E}[\mathcal{E}_t(x)] = x$ forces $\mathcal{E}_t(\omega)$ to be almost surely continuous at $U_{t-1}(\omega)(q)$ (`WesStandingAssumption.ae_quantile_wesObservable_eq_at` in [Residuals.lean](Papers/arxiv_2606_05560/Residuals.lean)), and left-continuity of realizations implies the identity simultaneously for all $q \in (0, 1)$. However, the simultaneous statement $\forall q \in (0, 1),\; V_t(\omega)(q) = \mathcal{E}_t(\omega)(U_{t-1}(\omega)(q))$ can fail with probability $1$ for discontinuous non-decreasing maps: for stochastic rounding $\mathcal{E}_t(\omega)(x) = \lfloor x - U_t(\omega)\rfloor + U_t(\omega) + 1/2$ with i.i.d. $U_t \sim \mathrm{Uniform}(0, 1)$ and $\mu_0 = \mathrm{Uniform}(0, 1)$, all Assumption 1 moment hypotheses hold ($\sigma_t^2 = 1/12$, $\kappa_t = 1/80$), yet at $q = U_1(\omega) \in (0, 1)$ one has $U_0(q) = q$, $V_1(\omega)(q) = q - 1/2$, and $\mathcal{E}_1(\omega)(U_0(q)) = q + 1/2$ almost surely.
- **Counterexamples in [Errata.lean](Papers/arxiv_2606_05560/Errata.lean)**: `erratum_simultaneous_quantile_identity_fails` and `erratum_not_ae_forall_quantile_identity` on `stochasticRoundStandingAssumption` (`stochasticRoundMeasure`) with initial distribution `stdUniformWasserstein`.
- **Formalization**: Proved without continuity assumptions for the $L^2((0, 1))$ quantile identity (`quantileLp_wassersteinPushforward_ae` in `PaperLib/MeasureTheory/OptimalTransport/OneDimensionalQuantile.lean` and `quantileLp_wesProcess_eq` in [Process.lean](Papers/arxiv_2606_05560/Process.lean)) and for the fixed-$q$ almost-sure pointwise identities (`WesStandingAssumption.ae_quantile_wesObservable_eq_at` and `WesStandingAssumption.ae_quantileResidual_wesProcess_eq_at` in [Residuals.lean](Papers/arxiv_2606_05560/Residuals.lean)), while establishing the simultaneous $\forall q \in (0, 1)$ identity under left-continuity in `WesStandingAssumption.ae_quantile_wesObservable_eq_of_leftContinuous` ([Process.lean](Papers/arxiv_2606_05560/Process.lean)).

## Source & Attribution

- **Title**: *Wasserstein Exponential Smoothing for Distributional Time Series Forecasting*
- **Author(s)**: Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen
- **Copyright**: Copyright © 2026 Takuo Matsubara, Peiwen Jiang, Minh-Ngoc Tran, Wilson Ye Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05560 (`arXiv:2606.05560v2`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Prerequisite Modules

The paper's objects are modeled directly on canonical `TauCeti` and `PaperLib` probability and optimal-transport types:

- `TauCeti.WassersteinSpace 2 ℝ` (`W_2(\mathbb{R})`) and the quantile isometry `TauCeti.WassersteinSpace.quantileLp` into `L^2((0, 1))`.
- `PaperLib/MeasureTheory/OptimalTransport/OneDimensionalQuantile.lean`: one-dimensional displacement interpolation (`MeasureTheory.wassersteinInterp`), Monge optimal transport (`MeasureTheory.mongeTransport1D`), monotone pushforwards (`MeasureTheory.wassersteinPushforward`), and population 2-Fréchet means (`MeasureTheory.IsWassersteinFrechetMean`).
- `PaperLib/Statistics/Asymptotic/StochasticEquicontinuity.lean`: stochastic boundedness (`ProbabilityTheory.IsStochBounded`), $L^2$ convergence in probability, stochastic Lipschitz equicontinuity (`ProbabilityTheory.IsStochLipschitzOn`), uniform convergence in probability (`ProbabilityTheory.exists_measurable_envelope_tendstoInMeasure_of_isCompact`), and extremum estimator consistency (`ProbabilityTheory.tendstoInMeasure_argmin_of_isCompact`).
- `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.uniformMeasure`, and `MeasureTheory.Measure.infinitePi` for the concrete infinite-product benchmark realizations.

## Module Map

- `Papers/arxiv_2606_05560.lean`: top-level public export of all paper modules.
- `Papers/arxiv_2606_05560/Process.lean`: jointly measurable a.s. non-decreasing `RandomPushforwardMap`s (without continuity restrictions), `WesStandingAssumption`, WES Process (Definition 3), Quantile Residual (Definition 4), Error-Correction Form (Proposition 1), and WES Filter (Definition 1, Sections 3.2–3.5 and 4).
- `Papers/arxiv_2606_05560/Residuals.lean`: conditional mean-zero, martingale-difference orthogonality, fixed-$q$ almost-sure pushforward quantile identities, and conditional/unconditional second- and fourth-moment properties of quantile residuals (Lemma 1).
- `Papers/arxiv_2606_05560/Moments.lean`: cumulative quantile residuals (Definition 6), model-quantile residual decomposition (Lemma 2), geometric weight sums (Lemma 3), and second/fourth-moment and exponential autocovariance bounds for $G_t^\theta$ (Lemma 4).
- `Papers/arxiv_2606_05560/PathProperties.lean`: population 2-Fréchet mean stationarity (Proposition 2), corrected residual autocovariance (Proposition 3), pointwise quantile identities on $(0, 1)$, and atomless Monge transport bridges.
- `Papers/arxiv_2606_05560/PointwiseConvergence.lean`: empirical predictive Wasserstein loss, Minimum Wasserstein Estimator predicates (Definition 2), quadratic decomposition (`A_T, B_T, C_T`), and pointwise convergence in probability of $L_T(\theta)$ to $L_\infty(\theta)$ (Theorem 1).
- `Papers/arxiv_2606_05560/SimulationModels.lean`: theoretical Gaussian shift and random sine pushforward models (Section 5, Appendix D.1), including exact moment calculations and concrete `Measure.infinitePi` probability space instances (`stdShiftMeasure`, `simSineMeasure`).
- `Papers/arxiv_2606_05560/UniformConvergence.lean`: measurability of the predictive loss, continuity of $L_\infty(\theta)$, uniform equicontinuity of $\frac{1}{T}\sum_{t=0}^{T-1} m_t^\theta$, explicit measurable stochastic Lipschitz coefficients, and uniform convergence in probability on compact subsets of $(0, 1)$ (Proposition 4).
- `Papers/arxiv_2606_05560/Consistency.lean`: strict identification at $\theta_*$, continuity of $\theta \mapsto L_T(\theta, \omega)$ and existence of Minimum Wasserstein Estimators on compact subsets of $[0, 1]$, consistency in probability (Theorem 2), and joint non-vacuity witnesses on `stdShiftMeasure` and `simSineMeasure`.
- `Papers/arxiv_2606_05560/Errata.lean`: genuine-carrier counterexamples and technical witnesses supporting `## Formalization Notes` (and confirming non-$L^2(\mathbb{R}, dx)$ behavior for monotone pushforward maps).

## Scope

- **Faithfulness & Formalization notes**: All compiled definitions, lemmas, propositions, and theorems in `arXiv:2606.05560v2` (Sections 3–5 and Appendices A–D.1) are formalized faithfully, incorporating the corrections documented in `## Formalization Notes` (with Cesàro variance limit existence $C_\infty = \lim_{T\to\infty} \frac{1}{T}\sum_{t=1}^T \sigma_t^2$ passed explicitly in Proposition 4 / Theorem 1 and $C_\infty > 0$ in Theorem 2, both proved unconditionally on `stdShiftMeasure` and `simSineMeasure`).
- **Empirical and Software Sections**: Numerical benchmark plots and Monte Carlo runtime tables in Section 5, empirical data applications in Section 6 (high-frequency equity index returns and smart-meter electricity demand), quantile quadrature discretization remarks in Appendix D.2, and the Python package description in Appendix E (`Wesmooth`) contain no mathematical theorems and are not formalized as code or data wrappers.
