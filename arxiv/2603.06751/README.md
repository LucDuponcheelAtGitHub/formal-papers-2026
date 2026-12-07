# Formalization of Nixson et al. (`arXiv:2603.06751v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Parameter Identifiability Under Limited Experimental Data in Age-Structured Models of the Cell Cycle*
- **Author(s)**: Ruby E. Nixson, Helen M. Byrne, Joe M. Pitt-Francis, Philip K. Maini
- **Copyright**: Copyright © 2026 Ruby E. Nixson, Helen M. Byrne, Joe M. Pitt-Francis, Philip K. Maini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.06751 (`arXiv:2603.06751v1`); arXiv q-bio.CB (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the analytical cell-cycle PDE, balanced
exponential growth (BEG), structural identifiability, and Dirichlet statistical inference theory
from `arXiv:2603.06751` (`article_text.tex` and `si.tex`, `arXiv:2603.06751v1`).

All definitions, theorems, and errata counterexamples in [`Papers/arxiv-2603.06751.lean`](Papers/arxiv_2603_06751/)
and its six modules are verified inside `namespace Papers.arxiv_2603_06751` with zero `sorry`
under **standard Lean axioms** only (`propext`, `Classical.choice`, `Quot.sound`).

Three localized statement discrepancies found in the Supplementary Information (`si.tex`) are
resolved with compiling counterexamples on genuine carriers and sharp corrected statements in
[Formalization Notes](#formalization-notes). Computational scripts from the source paper (time-dependent WENO PDE
numerical integration, SciPy `differential_evolution` optimization, PINTS MCMC sampling, and
10,000-seed Monte Carlo selection) are outside the mathematical theorem scope, while the
exact objective functions, log-likelihood, profile likelihood, confidence sets, and RKO/U2OS
parameter feasibility checks are formalized explicitly.

## Module Map

| Module | Source Coverage | Key Results Formalized |
| :--- | :--- | :--- |
| [`DelayedGamma.lean`](Papers/arxiv_2603_06751/DelayedGamma.lean) | `article_text.tex` §§2, 4 (`eqs. 9–10, 19–20, 25–26`) | `delayedGammaMeasure`, `delayedGammaHazard`, asymptotic convergence `μ(a) → β`, mean/variance/CV, rate inversion `delayedGammaRateOfCV`, survival hazard ODE, Laplace integrals |
| [`CellCyclePDE.lean`](Papers/arxiv_2603_06751/CellCyclePDE.lean) | `article_text.tex` §§2–4.1 (`eqs. 1–8, 11–18, 21–24`) | `IsCellCyclePDESolution`, BEG proportions `beg*Prop` and unit sum, separable derivation `separable_beg_derivation`, unique `λ > 0` (`existsUnique_pos_charRoot`), non-vacuity, identifiable groupings `η₁, η₂, η₃ ∈ (1/2, 1)` |
| [`CaseOneIdentifiability.lean`](Papers/arxiv_2603_06751/CaseOneIdentifiability.lean) | `si.tex` §A.1.1; `article_text.tex` §§4.1, 4.3.2 (`eqs. 32–33`, Fig. 3) | `meanOfGrouping`, `varOfGrouping`, partial derivative signs, sharp inf/sup for mean and variance over `caseOneFeasible`, doubling rate `growthRateOfDoublingTime`, delay bounds `T₁*, T₂*, T₃*`, monotonicity of `meanRelDiff` |
| [`DirichletInference.lean`](Papers/arxiv_2603_06751/DirichletInference.lean) | `article_text.tex` §§4–4.3, Tables 1–4, `eqs. 27, 34`; `si.tex` §§A.2–A.3 | Dirichlet moments and scaling, `(G₁, Q)` subcomposition conditional independence (`condDistrib_subcompG1Q_sg2`), `sseObjective`, `dirichletErrorSD`, `dirichletLogLikelihood`, `profileLikelihood`, `ci95Set`, joint RKO/U2OS feasibility, Errata 2 & 3 witnesses |
| [`CaseTwoIdentifiability.lean`](Papers/arxiv_2603_06751/CaseTwoIdentifiability.lean) | `si.tex` §A.1.2 (`eqs. 44–47`); `article_text.tex` §4.2 | Quadratic branches `α₁±(β₁)`, global `α₁⁺` infeasibility, unique `β̂₁` and closed-form `β₁*`, strict monotonicity of `α₁⁻`, exact open interval `(β̂₁, β₁*)` (`mem_caseTwoFeasible_iff`), narrowed variance bounds, Erratum 1 endpoint witness |
| [`ReducedModel.lean`](Papers/arxiv_2603_06751/ReducedModel.lean) | `article_text.tex` §4.3.2 (`eqs. 28–33`, Fig. 5) | Two-phase `IsReducedCellCyclePDESolution`, reduced BEG proportions and profiles, unique `λ > 0`, non-vacuity, reduced delay upper bounds and Figure 5 sanity bounds |

## Formalization Notes

- **Case 2 right endpoint (`si.tex` line 78)**: The claim `T₁ > 0` for all `β₁ ∈ [β̂₁, β₁*]` fails
  at `β₁ = β₁*` (`α₁⁻(β₁*) = 1 / CV₁²`, `T₁ = 0`); the exact feasible region is `(β̂₁, β₁*)`
  (`si_line78_endpoint_delay_zero`, `rko_u2os_caseTwo_endpoint_counterexample`).
- **Conditional Dirichlet normalization (`si.tex` eq. (51), line 121)**: The printed factor
  `1 / (s + g₂)` must be `1 / (1 - s - g₂)` (`sum_div_sg2_ne_one_of_simplex`,
  `rkoTable1_div_sg2_ne_one`).
- **Bayesian prior upper bound (`si.tex` line 137)**: The printed interval `[0.1, 1 / CVᵢ]` omits
  the square in `1 / CVᵢ²` (`rkoFitAlphas_not_mem_si_prior_erratum`).

See [Formalization Notes](#formalization-notes) for detailed citations and sharp repaired statements.

This document records statement discrepancies encountered in the compiled source text
`arXiv:2603.06751` (`arXiv:2603.06751v1`: Ruby E. Nixson, Helen M. Byrne,
Joe M. Pitt-Francis, Philip K. Maini, *Parameter Identifiability Under Limited Experimental Data
in Age-Structured Models of the Cell Cycle*) during formalization in Lean 4, together with
compiling counterexamples and sharp corrected formulations verified under standard Lean axioms.

### 1. Closed vs. Open Rate Interval in Case 2 Identifiability (`si.tex` Section A.1.2, line 78)

- **Compiled location**: `si.tex`, Section A.1.2, line 78
  (`arXiv:2603.06751v1`).
- **Printed claim**: *"It is possible to prove that $T_1 > 0$ for all $\beta_1 \in [\hat{\beta}_1, \beta_1^*]$."*
- **Discrepancy**: At the right endpoint $\beta_1 = \beta_1^* = L / (\exp(-CV_1^2 \log \eta_1) - 1)$,
  the lower quadratic branch satisfies $\alpha_1^-(\beta_1^*) = 1 / CV_1^2$, which forces
  $$T_1 = \frac{\sqrt{\alpha_1}(1 - CV_1 \sqrt{\alpha_1})}{CV_1 \beta_1} = 0,$$
  violating the strict positivity constraint $T_1 > 0$ (and likewise at the left endpoint
  $\beta_1 = \hat{\beta}_1$, one has $\alpha_1^-(\hat{\beta}_1) = 1$, on the boundary of $\alpha_1 > 1$).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2603_06751.si_line78_endpoint_delay_zero`
    (`Papers/arxiv-2603.06751/CaseTwoIdentifiability.lean`): for any $L > 0$, $1/2 < \eta < 1$,
    $0 < CV < 1$, at $\beta = \mathrm{caseTwoBetaStar}\ L\ \eta\ CV \in [\hat{\beta}, \beta^*]$,
    proves $1 < \alpha_1^-(\beta)$, $0 < \beta$, $\alpha_1^-(\beta) = 1 / CV^2$,
    `groupingValue L α β T = η`, `delayedGammaCV α β T = CV`, yet `T = 0` (`¬ (0 < T)`).
  - `Papers.arxiv_2603_06751.rko_u2os_caseTwo_endpoint_counterexample`
    (`Papers/arxiv-2603.06751/CaseTwoIdentifiability.lean`): concrete instantiation on the RKO
    `G₁` grouping (`rkoEta 0`, `L = (log 2 / 22) * (1 + 0.061 / 0.246)`) and U2OS coefficient of
    variation (`u2osCVs 0 = 0.42`), proving both the right-endpoint counterexample (`T = 0`) and
    nonemptiness of the open feasible region.
- **Sharp corrected formulation**: Requiring `1 < α₁`, `0 < β₁`, and `0 < T₁` restricts `β₁`
  precisely to the open interval $(\hat{\beta}_1, \beta_1^*)$, proven as an exact equivalence in
  `Papers.arxiv_2603_06751.mem_caseTwoFeasible_iff`.

### 2. Normalizing Factor in Dirichlet Conditional Subcomposition (`si.tex` Section A.2, eq. (51))

- **Compiled location**: `si.tex`, Section A.2, equation (51) (line 121)
  (`arXiv:2603.06751v1`).
- **Printed formula**:
  $$\frac{1}{s + g_2}(\bar{G}_1, \bar{Q}) \mid (\bar{S} = s, \bar{G}_2 = g_2) \sim \mathrm{Dir}(c_1, c_4).$$
- **Discrepancy**: On the simplex $\bar{G}_1 + s + g_2 + \bar{Q} = 1$, normalizing $(\bar{G}_1, \bar{Q})$
  to sum to $1$ requires dividing by $\bar{G}_1 + \bar{Q} = 1 - s - g_2$. Dividing by $s + g_2$
  instead yields total mass $(1 - s - g_2) / (s + g_2) \neq 1$ whenever $s + g_2 \neq 1/2$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2603_06751.sum_div_sg2_ne_one_of_simplex`
    (`Papers/arxiv-2603.06751/DirichletInference.lean`): for any vector on the 3-simplex with
    $x_1 + x_2 \neq 0$ and $x_1 + x_2 \neq 1/2$, proves $(x_0 + x_3) / (x_1 + x_2) \neq 1$.
  - `Papers.arxiv_2603_06751.rkoTable1_div_sg2_ne_one`
    (`Papers/arxiv-2603.06751/DirichletInference.lean`): concrete refutation using the Table 1
    RKO mean proportions $(0.246, 0.539, 0.154, 0.061)$ (`rkoTable1Props`).
- **Sharp corrected formulation**: Defining `subcompG1Q x` via `dirichletNormalize ![x 0, x 3]`
  (which equals `![x 0 / (1 - x 1 - x 2), x 3 / (1 - x 1 - x 2)]` on the simplex,
  `subcompG1Q_eq_div_one_sub`), the formalization proves `hasLaw_subcompG1Q`,
  `indepFun_subcompG1Q_sg2`, and `condDistrib_subcompG1Q_sg2` against `dirichletMeasure ![c 0, c 3]`.

### 3. Prior Support Exponent in Bayesian Inference (`si.tex` Section A.3, line 137)

- **Compiled location**: `si.tex`, Section A.3, line 137
  (`arXiv:2603.06751v1`).
- **Printed statement**: *"use a uniform prior on $[0.1, 1/CV_i]$ for $\alpha_i$ ($i = 1, 2, 3$)."*
- **Discrepancy**: The upper endpoint omits the exponent $2$ on $CV_i$, contradicting the model
  constraint $1 < \alpha_i < 1 / CV_i^2$ (`article_text.tex` Section 4.3.1, line 460) and the
  author's own statement of the support $[0, 1/CV_i^2]$ twelve lines later (`si.tex` line 150).
  For the U2OS `S`-phase value $CV_2 = 0.13$ (Table 2), $1 / CV_2 = 100 / 13 \approx 7.692$
  excludes the fitted estimate $\alpha_2 = 8.08$ reported in Table 4.
- **Counterexample in Lean**:
  - `Papers.arxiv_2603_06751.rkoFitAlphas_not_mem_si_prior_erratum`
    (`Papers/arxiv-2603.06751/DirichletInference.lean`): proves
    `rkoFitAlphas 1 ∉ Set.Icc (1 / 10 : ℝ) (1 / u2osCVs 1)` while
    `rkoFitAlphas 1 ∈ Set.Icc (1 / 10 : ℝ) (1 / u2osCVs 1 ^ 2)`.

### Minor Notational Notes (Non-Substantive)

- In `article_text.tex` Section 4.1, equations (22)–(24) write $\eta_i(\alpha_i, \beta_i, \gamma_i)$
  on the left-hand side while $T_i$ appears on the right-hand side (`si.tex` eqs. (35)–(37) write
  $\eta_i(\alpha_i, \beta_i, T_i)$).
- In `article_text.tex` Section 4.2, Table 2 appends the unit label `(h)` to the dimensionless
  coefficients of variation $CV_1, CV_2, CV_3$.
- In `article_text.tex` Section 4.3.2, equations (28) and (30) print $\beta_4(P(t)), \beta_5(P(t))$
  and equation (31) prints $S_2(b, t)$, whereas Section 2 specifies constant density-independent
  rates $\beta_4, \beta_5$ and phase variable $S(b, t)$.
