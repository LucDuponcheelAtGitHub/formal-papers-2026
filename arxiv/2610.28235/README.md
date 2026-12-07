# Likelihood-Based Confidence Curves for Bounded Parameters

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hedvig Borgen Reiersrud, Clara Bertinelli Salucci, Riccardo De Bin, and Alessandra Rosalba Brazzale, *Likelihood-Based Confidence Curves for Bounded Parameters* (`arXiv:2610.28235v1`).

## Formalization Notes

1. **Corner-branch threshold asymptotics (`template.tex:383`, Section 3.2.3 `Both dimensions bounded`, Paragraph `Corner branch`)**:
   - **Compiled claim (`arXiv:2610.28235v1`)**: *"As $\mu$ moves into the interior of $M_2$, the thresholds $-\lambda_1, -\lambda_2 \to -\infty$ and so $I_0(t;\mu) \to 0$, meaning the corner branch becomes negligible."*
   - **Note**: Here $\lambda = \Sigma^{-1}\mu = (a\mu_1 + b\mu_2,\, b\mu_1 + c\mu_2)^\top$ with $b = -\rho / \{\sigma_1\sigma_2(1-\rho^2)\}$. Whenever $\rho > 0$, the dual cone $\{x : a x_1 + b x_2 > 0,\, b x_1 + c x_2 > 0\}$ is strictly smaller than the interior $(0, \infty)^2$ of $M_2 = [0, \infty)^2$. Along any interior ray $\mu \in (0, \infty)^2$ with $\mu_2/\sigma_2 > \rho^{-1}(\mu_1/\sigma_1)$, we have $\lambda_1 \to -\infty$ and therefore $-\lambda_1 \to +\infty$ rather than $-\infty$.
   - **Counterexample & adjusted formulation (`Papers/arxiv_2610_28235/Errata.lean`, `Papers/arxiv_2610_28235/BivariateTwoBoundedDist.lean`)**: At $\sigma_1 = \sigma_2 = 1$ and $\rho = 1/2$, the interior sequence $\mu_n = (n + 1, 3(n + 1)) \in (0, \infty)^2$ (`cornerThresholdCounterexampleMu`) satisfies $\mu_{n,1}, \mu_{n,2} \to +\infty$ while $-\lambda_1(\mu_n) = \frac{2}{3}(n + 1) \to +\infty$ (`tendsto_neg_precLambda_counterexample_atTop`). However, the conclusion $I_0(t; \mu) \to 0$ as $\mu_1, \mu_2 \to +\infty$ remains true unconditionally: `tendsto_min_neg_precLambda_atBot` shows $\min(-\lambda_1, -\lambda_2) \to -\infty$ for all $\sigma_1, \sigma_2 > 0$ and $|\rho| < 1$ (and both $-\lambda_1, -\lambda_2 \to -\infty$ whenever $\rho \le 0$ or $\mu$ stays inside the positive dual cone), and `tendsto_branchProb0_atTop` proves $I_0(t; \mu_n) \to 0$.

## Source & Attribution

- **Title**: *Likelihood-Based Confidence Curves for Bounded Parameters*
- **Author(s)**: Hedvig Borgen Reiersrud, Clara Bertinelli Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale
- **Copyright**: Copyright © 2026 Hedvig Borgen Reiersrud, Clara Bertinelli Salucci, Riccardo De Bin, Alessandra Rosalba Brazzale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28235 (`arXiv:2610.28235v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalizable mathematical definitions, constructions, and theorems in `arXiv:2610.28235v1` are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_28235`, built on canonical probability, measure-theoretic, matrix-analytic, and statistical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Section 2 & Section 5.2 (`ConfidenceCurves.lean`)**: Confidence curves induced by confidence distributions (`|1 - 2 C(θ; X)|`), preservation of `U(0, 1)` calibration, likelihood-ratio confidence curves and regions (`F_{χ²_k}(q(θ; X))`), signed likelihood root in one dimension, and unbounded reference interval lengths (`2 z_{1-α/2} σ`) and bivariate Mahalanobis ellipse areas (`π √(det Σ) F_{χ²_2}^{-1}(1 - α)`).
- **Section 3.1 (`ScalarBounded.lean`)**: Constrained scalar normal MLE `max(0, X)` on `[0, ∞)`, standardized branch function `B_δ(v)`, Chernoff's (1954) boundary mixture `(1/2) χ²_0 + (1/2) χ²_1`, Wu–Neale (2012) / Cowan (2011) piecewise null CDF, exact `U(0, 1)` calibration, deep-interior convergence to `χ²_1`, and Mandelkern's empty-interval contrast at `x = -1, σ = 1`.
- **Section 3.2.1–3.2.2 (`BivariateModel.lean`)**: Bivariate normal covariance `Σ`, precision matrix `Σ⁻¹`, lower-triangular Cholesky factor `L`, unconstrained `χ²_2` likelihood ratio statistic, constrained MLE on `[0, ∞) × ℝ`, independent standard normal whitening coordinates `(V, U)`, convolution representation `U² + B_δ(V)`, branch-split integral CDF, Self–Liang (1987) Case 6 boundary law `(1/2) χ²_1 + (1/2) χ²_2`, and deep-interior Wilks `χ²_2` limit.
- **Section 3.2.3 (`BivariateTwoBoundedBranches.lean`, `BivariateTwoBoundedDist.lean`, & `Errata.lean`)**: Four-branch partition (`C_I, C_{E_1}, C_{E_2}, C_0`) of `ℝ²` for `[0, ∞) × [0, ∞)`, constrained MLE optimality, Table 1 likelihood-ratio forms, total CDF branch decomposition, coordinate-swap symmetry, polar integral representation of `I_I(t; μ)`, one-dimensional Gaussian-CDF integrals for `I_{E_1}(t; μ)` and `I_{E_2}(t; μ)`, singular trivariate normal representation `Z = B W ~ N_3(0, B Σ⁻¹ Bᵀ)` (`det = 0`) for `I_0(t; μ)`, exact corner orthant weights `1/4 ± arcsin(ρ)/(2π)`, Self–Liang (1987) Case 7 boundary limit at `μ = (0, 0)`, deep-interior Wilks `χ²_2` limit, and the `Errata.lean` counterexample and amended threshold limit `min(-λ₁, -λ₂) → -∞` for `template.tex:383`.
- **Section 4 (`MomentMatching.lean`)**: General shifted-and-scaled chi-square moment matching (`c_j, ν_j`), inverse Mills ratios `λ_+, λ_-`, exact expectation and variance identities for the truncated-normal building blocks `A(a)` and `B(δ)` on `truncatedNormalMeasure`, one-bounded and two-bounded moment-matched approximations (Table 2), and exact boundary and deep-interior limits.
- **Section 6 (`SignalPlusBackground.lean`)**: Joint Poisson–Gaussian signal-plus-background model, 1D and `d`-channel log-likelihoods, observed Fisher information positive definiteness, Schur complement profile information, exact Woodbury inverse covariance `(μ + β)² / n + σ_β²` (1D) and `diag((μ_i + β_i)² / n_i) + Σ_β` (`d`-channel and `d = 2`), and global background profiling optimality.
- **Appendix A (`EstimatorBias.lean`)**: Exact 1D constrained MLE expectation bias `σ φ(μ₀/σ) - μ₀ Φ(-μ₀/σ) > 0`, boundary maximum `σ / √(2π)`, strict monotonicity, `< 0.01 σ` bound at `μ₀ = 2σ`, exact median unbiasedness on `[0, ∞)`, and product-measure separation of mean and median bias at `ρ = 0` in two dimensions.

Monte Carlo simulation figures and empirical coverage plots in Sections 2, 3, 5, 6, and Table 3 are numerical simulation benchmarks and are outside the scope of symbolic theorem proving. One minor asymptotic threshold remark in Section 3.2.3 (`template.tex:383`) is documented with a counterexample and amended bound in `## Formalization Notes` and `Papers/arxiv_2610_28235/Errata.lean`.

## Module Map

- `Papers/arxiv_2610_28235.lean` — Root umbrella importing all formalization modules.
- `Papers/arxiv_2610_28235/ConfidenceCurves.lean` — Confidence distributions, confidence curves, likelihood-ratio calibration, and unbounded reference lengths/areas (Sections 2 & 5.2).
- `Papers/arxiv_2610_28235/ScalarBounded.lean` — Bounded scalar normal MLE, Chernoff boundary law, Wu–Neale CDF, and Mandelkern example (Section 3.1).
- `Papers/arxiv_2610_28235/BivariateModel.lean` — Bivariate normal framework and one-bounded parameter space `[0, ∞) × ℝ` (Sections 3.2.1–3.2.2).
- `Papers/arxiv_2610_28235/BivariateTwoBoundedBranches.lean` — Four projection branches, constrained MLE, Table 1 forms, and total CDF split for `[0, ∞)²` (Section 3.2.3).
- `Papers/arxiv_2610_28235/BivariateTwoBoundedDist.lean` — Branch integral formulas (`I_I, I_{E_1}, I_{E_2}`), singular trivariate normal corner representation (`I_0`), Case 7 boundary limit, and Wilks limit (Section 3.2.3).
- `Papers/arxiv_2610_28235/MomentMatching.lean` — Shifted-and-scaled chi-square moment matching, truncated-normal building blocks `A(a)` and `B(δ)`, and 1D/2D approximations (Section 4).
- `Papers/arxiv_2610_28235/SignalPlusBackground.lean` — Poisson–Gaussian signal-plus-background model, observed information, and Schur-complement profile variance (Section 6).
- `Papers/arxiv_2610_28235/EstimatorBias.lean` — Mean and median bias of the constrained normal MLE in 1D and uncorrelated 2D models (Appendix A).
- `Papers/arxiv_2610_28235/Errata.lean` — Counterexample and amended threshold limit for the Section 3.2.3 corner-branch remark (`template.tex:383`).
