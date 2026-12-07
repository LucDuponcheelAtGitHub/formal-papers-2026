# Generalized Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V Connections

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mahouton Norbert Hounkonnou, *Generalized Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V Connections* (`arXiv:2609.35895v1`), covering all mathematical definitions, identities, reductions, and convergence results under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference source: Mahouton Norbert Hounkonnou, *Generalized Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V Connections*, `arXiv:2609.35895v1` (`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`).

### 1. Missing Factor $\eta$ in the First-Order Differential Equation for $\beta_n$

- **Compiled location**: Appendix A (`app:gamma-ode`), equation `eq:app-beta-first-order-system` (`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`).
- **Note**: Equation `eq:app-beta-first-order-system` prints
  $$\vartheta_\eta\beta_n = \frac{\eta^2 + (\alpha - n)n + (2n - \alpha - \beta_n)\beta_n - \gamma_n}{\eta - \gamma_n} - \gamma_n,$$
  omitting a factor of $\eta$ in front of the bracketed group $(\alpha - n)n + (2n - \alpha - \beta_n)\beta_n - \gamma_n$. Without this factor of $\eta$, the right-hand side is not dimensionally homogeneous in $\eta$ (since $\beta_n, \gamma_n$ scale linearly with $\eta$ in the $\alpha = 0, \eta = \mu$ specialization via $\gamma_1 = \mu - \beta_0^2$ and $(\gamma_{n+1}-\mu)(\gamma_n-\mu) = \mu(\beta_n-n)^2$).
- **Counterexample**: At the specialized parameters $\alpha = 0$, $\eta = \mu = 2$, and $n = 0$, we have $\vartheta_\mu \beta_0(2) = \gamma_1(2) = 2 - \beta_0(2)^2$ and $1 < \beta_0(2)$ (since $M_1(2) \ge 14/3 > 38/9 + 25/828 \ge M_0(2)$). Because $\gamma_0(2) = 0$, evaluating the literal unscaled right-hand side gives $(4 - \beta_0(2)^2 - \gamma_0(2))/(2 - \gamma_0(2)) - \gamma_0(2) = 2 - \frac{1}{2}\beta_0(2)^2 \ne 2 - \beta_0(2)^2 = \gamma_1(2)$ (since $\beta_0(2) > 1 > 0$). Proved in `Papers.arxiv_2609_35895.app_beta_first_order_unscaled_counterexample` (`Papers/arxiv_2609_35895/GammaDifferential.lean`).
- **Formalization**: The corrected equation is
  $$\vartheta_\eta\beta_n = \frac{\eta^2 + \eta\bigl[(\alpha - n)n + (2n - \alpha - \beta_n)\beta_n - \gamma_n\bigr]}{\eta - \gamma_n} - \gamma_n,$$
  proved for $\alpha = 0, \eta = \mu > 0$ in `Papers.arxiv_2609_35895.app_beta_first_order_specialized` (`Papers/arxiv_2609_35895/GammaDifferential.lean`).

### 2. Missing Factor $\frac{1}{2}$ on the Constant Term in the Scalar Second-Order ODE for $\gamma_n$

- **Compiled location**: Appendix A (`app:gamma-ode`), equation `eq:app-gamma-second-order-general` (`Arxiv_Hounkonnou1_Sept_27_2026_submitted.tex`) and its $\alpha = 0, \eta = \mu$ specialization `eq:app-gamma-second-order-specialized`.
- **Note**: Substituting $\beta_n = \frac{1}{2}(A_n - \alpha + n - 1)$ into the repaired first-order equation for $\vartheta_\eta \beta_n$ and clearing the denominator $2(1 - \gamma_n/\eta)$ yields a constant term of $\frac{1}{2}(n - \alpha - 1)(3n - \alpha + 1)$ in `eq:app-gamma-second-order-general`, and $\frac{1}{2}(n - 1)(3n + 1)$ in `eq:app-gamma-second-order-specialized`. Both equations omit the factor $\frac{1}{2}$ on that last term.
- **Counterexample**: At $n = 2$ and $\alpha = 0, \eta = \mu = 1$, the repaired specialized ODE (`app_gamma_second_order_specialized`) holds with constant term $\frac{1}{2}(2 - 1)(6 + 1) = \frac{7}{2}$, whereas the printed equation has constant term $(2 - 1)(6 + 1) = 7 \ne \frac{7}{2}$. Proved in `Papers.arxiv_2609_35895.app_gamma_second_order_unhalved_counterexample` (`Papers/arxiv_2609_35895/GammaDifferential.lean`).
- **Formalization**: Restoring the factor $\frac{1}{2}$ in front of $(n - \alpha - 1)(3n - \alpha + 1)$ (and $(n - 1)(3n + 1)$ when $\alpha = 0$) makes both scalar ODEs hold identically; proved in `Papers.arxiv_2609_35895.app_gamma_second_order_general` and `Papers.arxiv_2609_35895.app_gamma_second_order_specialized` (`Papers/arxiv_2609_35895/GammaDifferential.lean`).

## Source & Attribution

- **Title**: *Generalized Charlier Recurrence Coefficients: Hankel Formulas, Laguerre--Freud Dynamics, and Painlevé V Connections*
- **Author(s)**: Mahouton Norbert Hounkonnou
- **Copyright**: Copyright © 2026 Mahouton Norbert Hounkonnou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35895 (`arXiv:2609.35895v1`); arXiv nlin.SI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every theorem and lemma in `Papers.arxiv_2609_35895` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.
- Two minor typographical scaling omissions in Appendix A of `arXiv:2609.35895v1` (`eq:app-beta-first-order-system` and `eq:app-gamma-second-order-general` / `eq:app-gamma-second-order-specialized`) are documented with compiling counterexamples and proved in amended form; see `## Formalization Notes`.
- Floating-point rounding tables (`Table 1` and `Table 2`) and graphical plots (`Figure 1` and `Figure 2`) are represented by the exact mathematical definitions and theorems for the underlying recurrence sequences, residuals, cutoff maxima, and benchmark parameter set `μ ∈ {1/10, 1, 10}` at cutoff `N = 20`.

## Module Map

| Module | Source section(s) | Main contents |
|:--- |:--- |:--- |
| [`WeightMoments.lean`](Papers/arxiv_2609_35895/WeightMoments.lean) | Section 2 (`sec:weight-moments`) | Weight `\rho_\mu(k) = \mu^k/(k!)^2`, two-parameter specialization, discrete Pearson equation, moments `M_j(\mu)`, Bessel identities `M_0, \dots, M_5`, Euler derivative `(\mu d/d\mu)^j I_0(2\sqrt{\mu}) = M_j(\mu)`, monic orthogonal polynomials `P_n`, three-term recurrence `(\beta_n, \gamma_n)`, and initial values `\beta_0, \gamma_1`. |
| [`HankelDeterminants.lean`](Papers/arxiv_2609_35895/HankelDeterminants.lean) | Section 3 (`sec:hankel-coefficients`) | Positive definiteness of `[M_{j+k}(\mu)]_{j,k=0}^{n-1}`, `\Delta_n(\mu) > 0`, Gram determinant identities, `\gamma_n = \Delta_{n+1}\Delta_{n-1}/\Delta_n^2`, bordered Hankel determinant `\Lambda_n(\mu)`, `\beta_n = \Lambda_{n+1}/\Delta_{n+1} - \Lambda_n/\Delta_n`, and the `n = 2` counterexample against the fully shifted Hankel determinant. |
| [`MarkovFunction.lean`](Papers/arxiv_2609_35895/MarkovFunction.lean) | Section 4 (`sec:markov-jfraction`) | Unnormalized and normalized Markov functions `m(z)` and `\widehat{m}(z) = m(z)/M_0(\mu)`, asymptotic moment expansions, second-kind orthogonal polynomials `Q_n`, and Stieltjes/Padé remainder identities. |
| [`MarkovJFraction.lean`](Papers/arxiv_2609_35895/MarkovJFraction.lean) | Section 4 (`sec:markov-jfraction`) | Finite Jacobi continued-fraction convergents `J_n(z) = Q_n(z)/P_n(z)`, Padé order `O(z^{-(2n+1)})`, reality of zeros of `P_n`, and Weyl-circle convergence `J_n(z) \to \widehat{m}(z)` off `\mathbb{R}`. |
| [`LaguerreFreud.lean`](Papers/arxiv_2609_35895/LaguerreFreud.lean) | Section 5 (`sec:laguerre-freud`), Section 8.4 | Structure relation for `x^2 P_n(x - 1)`, strict bounds `0 < \gamma_n < \mu`, cumulative Hounkonnou--Hounga--Ronveaux equations and algebraic reduction to the local Laguerre--Freud system, scalar second-order difference equation for `\beta_n`, and leading asymptotics `\beta_n / n \to 1`, `\gamma_n \to \mu`. |
| [`TodaDeformation.lean`](Papers/arxiv_2609_35895/TodaDeformation.lean) | Sections 7.1–7.2 (`sec:toda-painleve`) | Differentiability of determinants and recurrence coefficients in `\mu > 0`, Toda differential equations `(\beta_n, \gamma_n)`, and Painlevé V representation `painleveFirstSol` of `\beta_n` in `t = \mu`. |
| [`TodaPainleve.lean`](Papers/arxiv_2609_35895/TodaPainleve.lean) | Sections 7.3–7.4 (`sec:toda-painleve`) | Higher-order `C^m` smoothness of `(\beta_n, \gamma_n)`, concrete second Painlevé V solution `y_n^{\mathrm{II}}(z)` constructed from `\gamma_n(z^2)` (`n \ge 1`), recovery of `\beta_n(z^2)`, and bidirectional Bäcklund equivalence with the `t = \mu` Painlevé V representation. |
| [`GammaDifferential.lean`](Papers/arxiv_2609_35895/GammaDifferential.lean) | Appendix A (`app:gamma-ode`) | Scalar second-order nonlinear ODE for `\gamma_n` in general `\alpha` and `\alpha = 0, \eta = \mu` specialization, plus Appendix A counterexamples and repairs. |
| [`RecursiveValidation.lean`](Papers/arxiv_2609_35895/RecursiveValidation.lean) | Section 1, Section 6 (`sec:recursive-computation`), Section 8, Section 9, Appendix B | Local Laguerre--Freud recursive algorithm, exact agreement with Hankel and orthogonal-polynomial coefficients, positivity diagnostics, recursive moment accumulation, exact vanishing of residuals and cross-validation errors, classical Charlier comparison, and unified synthesis theorem. |
