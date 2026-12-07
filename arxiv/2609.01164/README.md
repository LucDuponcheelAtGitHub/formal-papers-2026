# Early Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Susanne Ditlevsen and Peter Ditlevsen, *Early Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems* (`arXiv:2609.01164v1`).

## Formalization Notes

The following algebraic sign and factor discrepancies appear in the compiled manuscript `main.tex` (lines 1–642, `arXiv:2609.01164v1`). Each item is amended in the corresponding formalization module and verified by a compiling counterexample in [`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean).

1. **1D-to-2D stationary variance factor (`main.tex`, Section 3, line 486)**
   - *Manuscript statement*: Comparing the one-dimensional and two-dimensional models with identical noise intensity $\sigma$ and potential curvature $\alpha(\lambda)$, the manuscript writes $\mathrm{Var}(X_t^{[1D]}) = \frac{\sigma^2}{2\alpha(\lambda)} = \frac{1}{\eta}\mathrm{Var}(X_t^{[2D]})$.
   - *Correction*: Since $\mathrm{Var}(X_t^{[2D]}) = \frac{\sigma^2}{2\eta\alpha(\lambda)}$, the factor $1/\eta$ belongs on the 1D variance: $\mathrm{Var}(X_t^{[1D]}) = \eta\,\mathrm{Var}(X_t^{[2D]})$ (equivalently $\mathrm{Var}(X_t^{[2D]}) = \frac{1}{\eta}\mathrm{Var}(X_t^{[1D]})$).
   - *Formalization*: Amended in `oneDPosVar_eq_eta_mul_inertialPosVar` ([`InertialCovarianceAndDuffing.lean`](Papers/arxiv_2609_01164/InertialCovarianceAndDuffing.lean)); counterexample for $\eta \neq 1$ in `erratum_sec3_1d_2d_variance_ratio` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

2. **Swapped off-diagonal signs in the overdamped matrix exponential (`main.tex`, Section 3, lines 510–511)**
   - *Manuscript statement*: In the overdamped regime $D = \eta^2 - 4\alpha > 0$, the $(1,2)$ entry of $e^{A\Delta}$ is printed as $-e^{-\eta\Delta/2}\frac{2}{\sqrt{D}}\sinh(\frac{\sqrt{D}}{2}\Delta)$ and the $(2,1)$ entry is printed as $+e^{-\eta\Delta/2}\frac{2\alpha}{\sqrt{D}}\sinh(\frac{\sqrt{D}}{2}\Delta)$.
   - *Correction*: Differentiating at $\Delta = 0$ gives $\left.\frac{d}{d\Delta}\right|_{\Delta=0} e^{A\Delta} = A = \begin{bmatrix} 0 & 1 \\ -\alpha & -\eta \end{bmatrix}$, so the $(1,2)$ entry has a plus sign ($+e^{-\eta\Delta/2}\frac{2}{\sqrt{D}}\sinh(\frac{\sqrt{D}}{2}\Delta)$) and the $(2,1)$ entry has a minus sign ($-e^{-\eta\Delta/2}\frac{2\alpha}{\sqrt{D}}\sinh(\frac{\sqrt{D}}{2}\Delta)$).
   - *Formalization*: Amended in `exp_inertialDriftMat_overdamped` ([`InertialMatrixExp.lean`](Papers/arxiv_2609_01164/InertialMatrixExp.lean)); counterexample in `erratum_sec3_overdamped_offdiag_signs` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

3. **Eigenvalue signs for the colored-noise drift matrix (`main.tex`, Section 4, line 565)**
   - *Manuscript statement*: The text states that $A(\lambda) = \begin{bmatrix} -\alpha(\lambda) & 1 \\ 0 & -\beta \end{bmatrix}$ has eigenvalues $\alpha$ and $\beta$.
   - *Correction*: The eigenvalues corresponding to the stated eigenvectors $(1, 0)^\top$ and $(1/(\alpha - \beta), 1)^\top$ are $-\alpha(\lambda)$ and $-\beta$.
   - *Formalization*: Amended in `coloredDriftMat_charpoly`, `coloredDriftMat_mulVec_first`, and `coloredDriftMat_mulVec_second` ([`ColoredNoise.lean`](Papers/arxiv_2609_01164/ColoredNoise.lean)); counterexample in `erratum_sec4_eigenvalue_signs` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

4. **Lower-left entry of the colored-noise matrix exponential (`main.tex`, Section 4, line 579)**
   - *Manuscript statement*: The $(2,1)$ entry of $e^{A(\lambda)\Delta}$ is printed as $\frac{1}{2\beta(\alpha(\lambda)+\beta)}$.
   - *Correction*: Because $A(\lambda) = \begin{bmatrix} -\alpha(\lambda) & 1 \\ 0 & -\beta \end{bmatrix}$ is upper-triangular, $e^{A(\lambda)\Delta}$ is upper-triangular and its $(2,1)$ entry is $0$ for all $\Delta \in \mathbb{R}$.
   - *Formalization*: Amended in `exp_coloredDriftMat_of_ne` and `exp_coloredDriftMat_eq` ([`ColoredNoise.lean`](Papers/arxiv_2609_01164/ColoredNoise.lean)); counterexample in `erratum_sec4_matrix_exp_lower_left` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

5. **Missing factor $2\beta$ in the denominator of $COV_{12}$ (`main.tex`, Section 4, line 595)**
   - *Manuscript statement*: In the lag-$\Delta$ autocovariance matrix $e^{A(\lambda)\Delta}\Omega(\lambda)$, the $(1,2)$ entry is printed as $COV_{12} = \sigma^2 \frac{(\alpha(\lambda)+\beta)e^{-\beta\Delta} - 2\beta e^{-\alpha(\lambda)\Delta}}{(\alpha(\lambda)+\beta)(\alpha(\lambda)-\beta)}$.
   - *Correction*: Multiplying $e^{A(\lambda)\Delta}$ by $\Omega(\lambda) = \frac{\sigma^2}{2\beta}\begin{bmatrix} \frac{1}{\alpha(\alpha+\beta)} & \frac{1}{\alpha+\beta} \\ \frac{1}{\alpha+\beta} & 1 \end{bmatrix}$ yields a factor of $2\beta$ in the denominator: $COV_{12} = \sigma^2 \frac{(\alpha(\lambda)+\beta)e^{-\beta\Delta} - 2\beta e^{-\alpha(\lambda)\Delta}}{2\beta(\alpha(\lambda)+\beta)(\alpha(\lambda)-\beta)}$.
   - *Formalization*: Amended in `coloredAutoCov_eq_of_ne` ([`ColoredNoise.lean`](Papers/arxiv_2609_01164/ColoredNoise.lean)); counterexample at $\Delta = 0$ ($2\beta \neq 1$) in `erratum_sec4_autocov_entry_12` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

6. **Sign in baseline variance matching for colored vs. white noise (`main.tex`, Section 4, line 607)**
   - *Manuscript statement*: For matching the colored-noise variance $\mathrm{Var}(X_t^{[\mathrm{red}]}) = \frac{\sigma^2(\beta)}{2\alpha(\lambda_0)\beta(\alpha(\lambda_0)+\beta)}$ to the white-noise variance $\mathrm{Var}(X_t^{[\mathrm{white}]}) = \frac{\sigma^2}{2\alpha(\lambda_0)}$ at baseline $\lambda_0 = -0.8$, the manuscript writes $\sigma^2(\beta) = \beta(\alpha(\lambda_0) - \beta)$ and $\sigma^2 = \sigma^2(\beta)/(\beta(\alpha(\lambda_0) - \beta))$.
   - *Correction*: Matching $\frac{\sigma_{\mathrm{red}}^2}{2\alpha_0\beta(\alpha_0+\beta)} = \frac{\sigma_{\mathrm{white}}^2}{2\alpha_0}$ requires a plus sign: $\sigma_{\mathrm{white}}^2 = \frac{\sigma_{\mathrm{red}}^2}{\beta(\alpha_0 + \beta)}$ (equivalently $\sigma_{\mathrm{red}}^2 = \sigma_{\mathrm{white}}^2\,\beta(\alpha_0 + \beta)$).
   - *Formalization*: Amended in `coloredPosVar_eq_matched` and `coloredPosVar_gt_white_of_matched` ([`ColoredNoise.lean`](Papers/arxiv_2609_01164/ColoredNoise.lean)); counterexample for $\beta > \alpha_0 > 0$ in `erratum_sec4_variance_matching_sign` ([`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean)).

### Regime Restriction

- **2D vs. 1D autocorrelation comparison (`main.tex`, Section 3, line 514)**: The manuscript prose states that the autocorrelation is "always larger for the 2D than for the 1D model." Because the comparison against $e^{-\alpha\Delta}$ can fail at sufficiently large lag $\Delta$ when $\eta \le 1 + \alpha$, the formalized theorem `exp_lt_inertialPosAutocorr_of_overdamped` ([`InertialCovarianceAndDuffing.lean`](Papers/arxiv_2609_01164/InertialCovarianceAndDuffing.lean)) restricts this claim to the overdamped large-damping regime `1 + alpha < eta` and `4 * alpha < eta^2`.

## Source & Attribution

- **Title**: *Early Warning Signals Can Vanish or Amplify: Dimensionality in Complex Systems*
- **Author(s)**: Susanne Ditlevsen, Peter Ditlevsen
- **Copyright**: Copyright © 2026 Susanne Ditlevsen, Peter Ditlevsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01164 (`arXiv:2609.01164v1`); arXiv `math.DS` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled manuscript coverage**: Formalizes every mathematical definition, derivation, equilibrium/spectral classification, covariance/autocorrelation identity, and asymptotic limit in the compiled manuscript (`main.tex`, Sections 2–4, lines 1–642). Numerical Monte Carlo simulation plots (Figures 2–4) are outside the scope of symbolic proof.
- **Source discrepancies**: Six algebraic sign and factor discrepancies in `arXiv:2609.01164v1` are amended in the main modules and accompanied by compiling counterexamples in `Papers/arxiv_2609_01164/Errata.lean` (see `## Formalization Notes`).

## Module Overview

| Manuscript Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (`main.tex` lines 74–341) | [`MultidimensionalProjection.lean`](Papers/arxiv_2609_01164/MultidimensionalProjection.lean) | Orthogonal observation geometry $Z = \cos\theta\,X + \sin\theta\,Y$, saddle-node normal form linearization, stationary 2D Ornstein–Uhlenbeck variance divergence and masking, general non-Gaussian orthogonal variance bounds, lag-$\Delta$ autocorrelation limits, and tipping-proximity underestimation $f(\lambda_0, \lambda_t)$. |
| Section 3, Part I (`main.tex` lines 380–444, 463–475, 488–517) | [`InertialMatrixExp.lean`](Papers/arxiv_2609_01164/InertialMatrixExp.lean) | Second-order Langevin Gibbs–Boltzmann invariant density, Kramers–Fokker–Planck adjoint stationarity, Gaussian velocity marginal, linearized drift matrix spectrum, focus-to-node transition across $D = \eta^2 - 4\alpha = 0$, and exact matrix exponentials across complex, underdamped, overdamped, and critically damped regimes. |
| Section 3, Part II (`main.tex` lines 448–462, 476–487, 513–534) | [`InertialCovarianceAndDuffing.lean`](Papers/arxiv_2609_01164/InertialCovarianceAndDuffing.lean) | Finite-horizon covariance integral $\Omega_\Delta$, stationary covariance $\Omega$, continuous Lyapunov equation and strong $L^2$ Itô SDE realization, 1D/2D variance scaling, position/velocity autocorrelation limits, and the Kramers–Duffing double-well potential with Vieta trigonometric roots, stability, coalescence at $\lambda_c = 2/\sqrt{27}$, and variance-matched 1D/2D comparison. |
| Section 4 (`main.tex` lines 549–622) | [`ColoredNoise.lean`](Papers/arxiv_2609_01164/ColoredNoise.lean) | Colored-noise drift matrix $A(\lambda)$, eigenstructure, matrix exponential $e^{A(\lambda)\Delta}$, finite-horizon and stationary covariance matrices, continuous Lyapunov equation and strong $L^2$ Itô SDE realization, lag-$\Delta$ autocovariance, variance/autocorrelation limits, and strict enhancement/amplification over white noise. |
| Formalization notes (`main.tex` lines 486, 510–511, 565, 579, 595, 607) | [`Errata.lean`](Papers/arxiv_2609_01164/Errata.lean) | Compiling counterexamples demonstrating each algebraic sign and factor discrepancy in `arXiv:2609.01164v1` on the canonical model objects. |
