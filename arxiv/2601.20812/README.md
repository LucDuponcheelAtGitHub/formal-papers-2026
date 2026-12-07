# Effective Sample Size for Functional Spatial Data (`arXiv:2601.20812v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alfredo Alegría, John Gómez, Jorge Mateu, and Ronny Vallejos, *Effective Sample Size for Functional Spatial Data* (`arXiv:2601.20812v1`, 2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Effective Sample Size for Functional Spatial Data*
- **Author(s)**: Alfredo Alegría, John Gómez, Jorge Mateu, Ronny Vallejos
- **Copyright**: Copyright © 2026 Alfredo Alegría, John Gómez, Jorge Mateu, Ronny Vallejos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.20812 (`arXiv:2601.20812v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, propositions, identities, and analytical derivations in Sections 2, 3, and 4 of `arXiv:2601.20812v1` under standard Lean axioms:

- **Scalar ESS and Functional Random Fields (Section 2)**:
  Constructs the canonical separable infinite-dimensional Hilbert space $\mathcal{H} = L^2([0, 1])$ (`Lp ℝ 2 unitIntervalMeas`), formalizes Griffith's scalar effective sample size $\mathrm{ESS} = n^2 (\mathbf{1}_n^\top \mathbf{R} \mathbf{1}_n)^{-1}$ with its extreme regimes ($\mathrm{ESS} = 1$, $\mathrm{ESS} = n$, $1 \le \mathrm{ESS} \le n$, and $\mathrm{ESS} > n$ under negative net correlation), defines mean functions and covariance operators $C_{\bm{s}_1, \bm{s}_2}$, establishes trace-class membership and continuous-kernel diagonal integral identities, defines weak stationarity and isotropy, proves Cauchy–Schwarz lag-zero maximality $|\sigma_{\mathrm{tr}}(h)| \le \sigma_{\mathrm{tr}}(0)$ and vanishing under independence, and derives $\gamma_{\mathrm{tr}}(h) = \sigma_{\mathrm{tr}}(0) - \sigma_{\mathrm{tr}}(h)$.
- **Functional Effective Sample Size and Empirical Estimation (Subsections 3.1–3.2)**:
  Defines $\mathrm{ESS}_{\mathcal{F}} = n^2 \sigma_{\mathrm{tr}}(0) (\sum_{i,j=1}^n \sigma_{\mathrm{tr}}(\|\bm{s}_i - \bm{s}_j\|))^{-1}$, proves $1 \le \mathrm{ESS}_{\mathcal{F}} \le n$ under $\sigma_{\mathrm{tr}}(h) \ge 0$ (both via Hilbert-space Cauchy–Schwarz and pointwise kernel dominance), proves $\mathrm{ESS}_{\mathcal{F}} = n$ under uncorrelated/independent curves and $\mathrm{ESS}_{\mathcal{F}} = 1$ under constant pointwise covariance, proves strict increase $\mathrm{ESS}_{\mathcal{F}}^{(n+1)} > \mathrm{ESS}_{\mathcal{F}}^{(n)}$ upon adding an independent functional observation, constructs a non-degenerate isotropic functional random field witness, and formalizes the empirical trace-covariogram, empirical trace-variogram, and plug-in estimators.
- **Functional Autoregressive $\mathrm{FAR}(1)$ Model (Subsections 3.3–3.4)**:
  Constructs the self-adjoint positive autoregressive operator $\Psi$ on $L^2([0, 1])$ together with its continuous symmetric Mercer kernel realization, derives the stationary modal variance $\eta_k^2 / (1 - \lambda_k^2)$ and geometric lag-$h$ trace-covariogram $\sigma_{\mathrm{tr}}(h) = \sum_{k=0}^\infty \lambda_k^h \eta_k^2 / (1 - \lambda_k^2)$ for stationary $\mathrm{FAR}(1)$ processes (instantiated on a non-degenerate two-mode process), proves the weighted harmonic mean identity $\mathrm{ESS}_{\mathcal{F}} = (\sum_{k=0}^\infty p_k / \mathrm{ESS}_k)^{-1}$, and establishes the white-noise limit $\lim_{\lambda_0 \to 0^+} \mathrm{ESS}_{\mathcal{F}}(\lambda_0) = n$ and parameter monotonicity theorems with respect to $\lambda_0$ and $\eta_0$.
- **Parametric Covariance Models and Functional Boxplot Stability Metrics (Section 4)**:
  Formalizes the Exponential, Spherical, and Gaussian trace-covariograms and trace-variograms, the sinusoidal planar coordinate projection, the least-squares variogram fitting objective, and the five functional boxplot subsampling stability metrics ($\mathrm{MD\text{-}L2}$, $\mathrm{MD\text{-}Sup}$, $\mathrm{CRD\text{-}Mean}$, $\mathrm{CRD\text{-}Sup}$, $\mathrm{CIP}$) alongside the median absolute discrepancy band half-width ($\mathrm{MAD}$) and their $L^1$--$L^2$--$L^\infty$ inequality hierarchy. External oceanographic datasets (NCEP GODAS vertical velocity records) and empirical numerical simulation tables from Section 4 are outside the scope of formalization.

## Module Map

- `Papers/arxiv_2601_20812/FunctionalSpace.lean`: Hilbert space $L^2([0, 1])$, Griffith's scalar ESS, mean functions, and covariance operators.
- `Papers/arxiv_2601_20812/KernelTrace.lean`: $\mathbb{N}$-indexed orthonormal Hilbert basis of $L^2([0, 1])$, continuous-kernel integral operators, and nuclear/trace-class identities for covariance operators.
- `Papers/arxiv_2601_20812/FunctionalField.lean`: Weak stationarity, isotropy, trace-covariogram, trace-variogram, and Cauchy–Schwarz lag-zero bounds.
- `Papers/arxiv_2601_20812/ParametricModels.lean`: Exponential, spherical, and Gaussian parametric trace-covariograms and trace-variograms, sinusoidal projection, and least-squares variogram loss.
- `Papers/arxiv_2601_20812/BoxplotMetrics.lean`: Functional boxplot comparison metrics ($\mathrm{MD\text{-}L2}$ in both MSE and RMSE scales, $\mathrm{MD\text{-}Sup}$, $\mathrm{CRD\text{-}Mean}$, $\mathrm{CRD\text{-}Sup}$, $\mathrm{CIP}$, $\mathrm{MAD}$) and inequality hierarchy.
- `Papers/arxiv_2601_20812/EffectiveSampleSize.lean`: Functional ESS definition, bounds, extreme regimes, strict monotonicity under independent observation addition, empirical/plug-in estimators, and non-degenerate isotropic field witness.
- `Papers/arxiv_2601_20812/FAR1Operator.lean`: Self-adjoint positive $\mathrm{FAR}(1)$ operator, Mercer integral kernel realization, and stationary $\mathrm{FAR}(1)$ process trace-covariogram expansion.
- `Papers/arxiv_2601_20812/FAR1ProcessWitness.lean`: Explicit non-degenerate two-mode stationary $\mathrm{FAR}(1)$ process construction on $L^2([0, 1])$.
- `Papers/arxiv_2601_20812/FAR1Model.lean`: Weighted harmonic mean identity for $\mathrm{FAR}(1)$ functional ESS, white-noise limit, and parameter monotonicity theorems.

## Formalization Notes

- **MD-L2 scale in Section 4 (`main.tex:632`, Table 1 at `main.tex:649-656`, `main.tex:668`)**: The prose in Section 4 (`main.tex:632`) describes $\mathrm{MD\text{-}L2}$ as *"the mean squared distance between medians"*, while the numerical entries in Table 1 (`main.tex:650-656`, e.g., Avg $\mathrm{MD\text{-}L2} = 2.37 \times 10^{-7}$ alongside Avg $\mathrm{MD\text{-}Sup} = 4.16 \times 10^{-7}$, with Avg $\mathrm{MAD} = 2.11 \times 10^{-7}$ at `main.tex:668`) are reported on the root mean squared error (RMSE) scale $\sqrt{\mathrm{MSE}}$. To represent both faithfully, `BoxplotMetrics.lean` defines `medianL2Discrepancy` as the literal MSE formula $\frac{1}{m}\sum_{t=0}^{m-1}(M_{\mathrm{full}}(t) - M_{\mathrm{sub}}(t))^2$ and `medianRmsDiscrepancy := Real.sqrt (medianL2Discrepancy ...)` for the Table 1 RMSE scale, with `medianAbsDiscrepancy_le_rms` and `medianRmsDiscrepancy_le_sup` capturing the hierarchy $\mathrm{MAD} \le \mathrm{MD\text{-}L2}_{\mathrm{RMS}} \le \mathrm{MD\text{-}Sup}$.
- **Spherical trace-covariogram domain (`main.tex:586-592`)**: `sphTraceCov` in `ParametricModels.lean` uses the exact piecewise guard `0 ≤ h ∧ h ≤ alpha` (`0` otherwise, including for `h < 0`), matching `main.tex:586-592`. Accordingly, continuity and factorization theorems are stated on the lag-distance domain `[0, ∞)` (`sphTraceCov_continuous`, `sphTraceCov_continuousOn`, `sphTraceVariogram_continuous`, `sphTraceVariogram_continuousOn`), `[0, α]` (`sphTraceCov_eq_factor_of_le`), and across `h = α` (`sphTraceCov_continuousAt_range`).
- **$\mathrm{FAR}(1)$ $0$-based mode indexing (`main.tex:455, 522, 536, 542`)**: `FAR1Operator.lean` and `FAR1Model.lean` index orthonormal eigenmodes by `k : ℕ` ($0$-based), so the $1$-based geometric parametrizations $\lambda_k = \lambda_0^k$ and $\eta_k = \eta_0^k$ ($k \ge 1$) in Subsection 3.4 are expressed as `lam₀ ^ (k + 1)` and `eta₀ ^ (k + 1)`.
