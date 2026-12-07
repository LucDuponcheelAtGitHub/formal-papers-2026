# Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with Applications to the Treatment of Nonresponse

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eitan Greenshtein and Ya'acov Ritov, *Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with Applications to the Treatment of Nonresponse* (`arXiv:2607.07516`).

## Source & Attribution

- **Title**: *Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with Applications to the Treatment of Nonresponse*
- **Author(s)**: Eitan Greenshtein, Ya'acov Ritov
- **Copyright**: Copyright © 2026 Eitan Greenshtein, Ya'acov Ritov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07516v1 (`arXiv:2607.07516v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All formalized definitions, lemmas, propositions, theorems, examples, algorithm properties, and table identities are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical measure-theoretic and probabilistic structures from `Mathlib`, `TauCeti`, and `PaperLib`.

- **Formalized mathematical content (`ConsistentVerII2.tex`)**:
  - **Section 1 & Section 2.1–2.2**: Mixture densities $f_G(y) = \int f(y \mid \theta)\, dG(\theta)$, Giry mixture measures, latent functional means $\eta_G = \mathbb{E}_G[\eta(\theta)]$, plug-in consistency under almost-sure weak convergence, tower and strong-law identities for $\eta(\theta) = \mathbb{E}_\theta[h(Y)]$, semiparametric maximum likelihood estimators (SPMLEs), model and functional identifiability, and the Greenshtein–Ritov self-consistency identity $\eta_{\hat G} = n^{-1}\sum_{i=1}^n \mathbb{E}_{\hat G}[\eta(\theta) \mid Y_i]$.
  - **Section 2.3**: Single-draw and finite-sample naive complete-case MAR/MNAR conditional bias identities when response indicators $I_i$ correlate positively with $h(Y_i)$.
  - **Section 3 (Examples 2–3) & Section 5**: Multi-attempt callback survey kernel on $\kappa S + 1$ outcomes, binomial and Poisson small-area strata kernels with positive-response stratum-mean identities, and the super-population Poisson stratum-size model for size-weighted population averages.
  - **Section 4.1–4.2 (Lemmas 1–2)**: Uniqueness of fitted SPMLE mixture densities $f_{\hat G_0}(Y_i) = f_{\hat G_1}(Y_i)$ over measure-convex prior classes, extension to censored observations $(Y_i I_i, I_i)$ and $P_{\hat G}(A^c)$, the acceptance-weighted prior reparametrization $dG^A(\theta) = P_\theta(A)\,dG(\theta)/\int P_\vartheta(A)\,dG(\vartheta)$, convexity of $\{G^A\}$, uniqueness of truncated fitted densities $f_{\hat G}(Y_i)/P_{\hat G}(A)$, and inverse-probability recovery of $\eta_G$ from $G^A$.
  - **Section 4.3 (Theorem 1 & Example 4)**: Unconditional total-variation consistency and quantitative rate $O_P(\sqrt{\xi(L_n/n)/\varepsilon + \nu(1/n)/(n\varepsilon)} + \xi(\varepsilon))$ for discrete SPMLEs over measure-convex mixture classes, the sub-geometric convergence rate $O_P((\log n / n)^{1/3})$, the sparse triangular-array Poisson counterexample vs. rescaled uniform convergence, the star-shaped size-biased mixture log-likelihood characterization, and uniform Poisson lower and sharp Chernoff–Markov tail bounds $\sum_{j \ge m} f_G(j) \le 2^{-m/2} + 4\beta/m^2$ under median and second-moment conditions.
  - **Section 4.4 (Assumption 1, Theorem 2, Examples 5–9)**: Consistency in probability of $\eta_{\hat G_n}$ under uniform finite-dimensional continuous approximation, Binomial and zero-truncated Binomial moment-ratio recovery (including the $K = 3$ non-uniqueness example), Poisson and zero-truncated Poisson zero-odds polynomial approximation, and Laguerre $L^2((0,\infty), e^{-\lambda}\,d\lambda)$ Hilbert-basis approximation of the latent mean $\eta_G = \int p\, dG$ for both the uncensored and zero-truncated Poisson–Binomial employment models.
  - **Section 4.5 (Algorithm 1) & Example 10 (Table 1)**: Convexity of the SPMLE set and identified functional interval $[\eta_G^-, \eta_G^+]$, concavity of the profile log-likelihood and inclusion in the Wilks confidence set $[\eta_G^L, \eta_G^U]$, EM log-likelihood monotonicity, constrained M-step optimality, fixed-point log-likelihood drop for the three-branch EM iteration (Algorithm 1), and exact rational evaluations of $P(K=0)$ across all four Beta–Binomial rows of Table 1.
- **Empirical / numerical boundaries**:
  - Monte Carlo simulation plots in Figures 1–2 (Example 10, lines 802–813) and the 2011–2015 CFPB consumer-complaint empirical data analysis (Example 11, lines 815–835) are empirical illustrations rather than mathematical theorems and are omitted.
  - Statement and formula discrepancies in the preprint are documented with repaired theorems and compiling counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Sections / Items Covered |
| :--- | :--- |
| [`Papers/arxiv-2607.07516.lean`](Papers/arxiv_2607_07516/) | Top-level umbrella re-exporting all formalization modules |
| [`Papers/arxiv-2607.07516/MixtureSpmle.lean`](Papers/arxiv_2607_07516/MixtureSpmle.lean) | Sections 1, 2.1, 2.2: mixture densities, Giry measures, SPMLE, identifiability, self-consistency |
| [`Papers/arxiv-2607.07516/CompleteCaseAndUniqueness.lean`](Papers/arxiv_2607_07516/CompleteCaseAndUniqueness.lean) | Section 2.3 (complete-case bias) and Section 4.1, Lemma 1 (SPMLE fitted-density uniqueness) |
| [`Papers/arxiv-2607.07516/CensoredTruncated.lean`](Papers/arxiv_2607_07516/CensoredTruncated.lean) | Section 4.2, Lemma 2 (censored/truncated SPMLE uniqueness, $G^A$) and Section 4.5 ($G^A$ recovery) |
| [`Papers/arxiv-2607.07516/BernoulliSurveyModels.lean`](Papers/arxiv_2607_07516/BernoulliSurveyModels.lean) | Example 1 (Bernoulli), Examples 2–3 (callback & strata models), Section 5 (super-population weights) |
| [`Papers/arxiv-2607.07516/TvConsistency.lean`](Papers/arxiv_2607_07516/TvConsistency.lean) | Section 4.3, Theorem 1 (unconditional TV consistency, Part 1 rate, and sub-geometric rate) |
| [`Papers/arxiv-2607.07516/PoissonExamples.lean`](Papers/arxiv_2607_07516/PoissonExamples.lean) | Section 4.3, Example 4 (sparse triangular Poisson, star-shaped MLE, uniform Poisson bounds) |
| [`Papers/arxiv-2607.07516/IdentifiableFunctionals.lean`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) | Section 4.4, Assumption 1, Theorem 2, and Examples 5–9 (Binomial, Poisson, Laguerre employment) |
| [`Papers/arxiv-2607.07516/PartialIdentificationEm.lean`](Papers/arxiv_2607_07516/PartialIdentificationEm.lean) | Section 4.5 (identified intervals, Wilks CI, Algorithm 1 EM M-step) and Example 10, Table 1 |
| [`Papers/arxiv-2607.07516/ErrataCounterexamples.lean`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) | Compiling counterexamples on canonical carriers for all items in [Formalization Notes](#formalization-notes) |

## Formalization Notes

This section records statement and formula discrepancies identified in the compiled LaTeX source `ConsistentVerII2.tex` (`arXiv:2607.07516`, Eitan Greenshtein and Ya'acov Ritov, *Empirical Bayes Estimation of the Mean of a Function of the Latent Variable with Applications to the Treatment of Nonresponse*), together with the repaired Lean 4 statements and compiling counterexamples in [`Papers/arxiv-2607.07516/ErrataCounterexamples.lean`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean).

---

### 1. Sample Log-Likelihood Display Typo (Section 4.1, lines 367–369)

- **Source statement**: In the proof of Lemma 1, lines 367–369 display
  $$\ell(G) = \log\Bigl(\sum_{i=1}^n \log \int f(Y_i \mid \theta)\, dG(\theta)\Bigr) = \log\Bigl(\sum_{i=1}^n f_G(Y_i)\Bigr),$$
  whereas line 362 writes $\log(\prod_{i=1}^n f_G(Y_i))$ and line 373 differentiates $\ell_n(G) = \sum_{i=1}^n \log f_G(Y_i)$.
- **Counterexample**: [`erratum_logLik_display_formula_ne`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) constructs $n = 2$, $f(\cdot \mid \cdot) \equiv e^1$, and $G = \delta_{()}$, where $\sum_{i=1}^2 \log f_G(Y_i) = 2$, $\log(\sum_{i=1}^2 \log f_G(Y_i)) = \log 2$, and $\log(\sum_{i=1}^2 f_G(Y_i)) = 1 + \log 2$ are pairwise distinct.
- **Formalization repair**: [`sampleLogLik`](Papers/arxiv_2607_07516/MixtureSpmle.lean) defines $\ell_n(G) = \sum_{i=1}^n \log f_G(Y_i)$, and [`mixtureDensity_eq_of_isSPMLE`](Papers/arxiv_2607_07516/CompleteCaseAndUniqueness.lean) proves Lemma 1 for this objective.

---

### 2. Sub-Geometric Convergence Rate Exponent Sign (Section 4.3, Theorem 1, line 461)

- **Source statement**: Line 461 states that under the sub-geometric hazard bound $\rho = \inf_m f_G(y_m)/\sum_{j \ge m} f_G(y_j) > 0$, $\|f_{\hat G} - f_G\|_{TV} = O_P(n^{1/3})$ (a positive exponent, which diverges as $n \to \infty$), whereas the proof on line 526 combines $\nu(\varepsilon) = O(|\log \varepsilon|)$ and $\xi(\varepsilon) = O(\varepsilon)$ to obtain the decaying rate $O_P((\log n / n)^{1/3})$.
- **Counterexample**: [`erratum_subgeom_rate_exponent_sign`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) proves $n^{1/3} \to +\infty$ while $(\log n / n)^{1/3} \to 0$ as $n \to \infty$.
- **Formalization repair**: [`exists_const_eventually_probReal_pmfTvDist_ge_rate`](Papers/arxiv_2607_07516/TvConsistency.lean) and [`tendsto_probReal_pmfTvDist_ge`](Papers/arxiv_2607_07516/TvConsistency.lean) prove Part 1's quantitative rate $O_P(\sqrt{\xi(L_n/n)/\varepsilon + \nu(1/n)/(n\varepsilon)} + \xi(\varepsilon))$ (uniformly over $\varepsilon > 0$) and unconditional total-variation consistency over measure-convex mixture classes without extra tail regularity, and [`exists_const_eventually_probReal_pmfTvDist_ge_rpow`](Papers/arxiv_2607_07516/TvConsistency.lean) proves the corrected $O_P((\log n / n)^{1/3})$ sub-geometric rate for Part 2.

---

### 3. Pointwise vs. Uniform Finite-Dimensional Approximation (Section 4.4, Assumption 1 & Theorem 2, lines 554–570)

- **Source statement**: Assumption 1(ii) (line 558) assumes pointwise convergence $h_m(f_G(\mathbf{y}_{1:m})) \to h(f_G(\mathbf{y}))$ as $m \to \infty$ for each fixed $G$, and Theorem 2 (lines 565–567) deduces $\eta_{\hat G_n} \xrightarrow{P} \eta_G$ from finite-dimensional convergence $(f_{\hat G_n}(y_1), \dots, f_{\hat G_n}(y_m)) \xrightarrow{P} (f_G(y_1), \dots, f_G(y_m))$ for each fixed $m$. Without uniform approximation in $m$ along the estimator sequence (or equicontinuity), pointwise convergence in $m$ does not commute with $n \to \infty$.
- **Counterexample**: [`erratum_assumption1_pointwise_nonuniform_counterexample`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) constructs the continuous finite-prefix approximations $h_m(v) = \max_{1 \le j < m} \min(1, 2^j v_j)$ converging pointwise to $h(p) = \sup_{j \ge 1} \min(1, 2^j p(j))$ for every probability distribution on $\mathbb{N}$, together with the sequence $G_n = (1 - 2^{-(n+1)})\delta_0 + 2^{-(n+1)}\delta_{n+1}$ satisfying $G_n(\{j\}) \to \delta_0(\{j\})$ for every $j \in \mathbb{N}$, yet $h(G_n) = 1$ for all $n$ whereas $h(\delta_0) = 0$.
- **Formalization repair**: [`UniformIdentifiableFunctional`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) (instantiated non-degenerately by [`uniformIdentifiableFunctional_binomial_latentMoment_one`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean)) requires uniform convergence $\sup_{G' \in \mathcal{G}} |h_m(f_{G'}(\mathbf{y}_{1:m})) - \eta_{G'}| \to 0$ as $m \to \infty$, under which [`tendsto_inProbability_functional_of_tendsto_finiteDim`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) and [`tendsto_inProbability_functional_of_tendsto_coord`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) establish $\eta_{\hat G_n} \xrightarrow{P} \eta_G$.

---

### 4. Zero-Truncated Binomial Denominator Sign and Zero-Truncated Poisson Target Weight (Section 4.4, Examples 5 & 7, lines 589 and 613)

- **Source statement**:
  1. In Example 5 (line 589), the zero-truncated Binomial denominator $1 - f_G(0)$ is written as $\sum_{m=1}^K (-1)^m \binom{K}{m} \mu_G(m)$, which has the opposite sign of $1 - \sum_{m=0}^K (-1)^m \binom{K}{m} \mu_G(m) = \sum_{m=1}^K (-1)^{m-1} \binom{K}{m} \mu_G(m)$.
  2. In Example 7 (line 613), approximating $\int e^{-\lambda}\, dG(\lambda)$ from $h_j(G) = \int \lambda^j e^{-\lambda}\, dG(\lambda) / (1 - \int e^{-\lambda}\, dG(\lambda))$ ($j \ge 1$) is written with $\|(\sum_{j=1}^M \alpha_{Mj}\lambda^j - \lambda^{-1}) e^{-\lambda}\mathbf{1}(\lambda > \varepsilon)\|_\infty \to 0$, where the target integrand for $\int e^{-\lambda}\, dG(\lambda)$ is $1 \cdot e^{-\lambda}$ rather than $\lambda^{-1} e^{-\lambda}$.
- **Counterexamples**: [`erratum_truncated_binomial_denom_sign`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) verifies at $K = 2, p = 1/2$ that $1 - (1 - p)^K = 3/4 \ne -3/4 = \sum_{m=1}^K (-1)^m \binom{K}{m} p^m$, and [`erratum_truncated_poisson_target_power`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) instantiates $G = \delta_2$ (supported on $(1, \infty)$) and proves that any polynomial sequence approximating $\lambda^{-1} e^{-\lambda}$ yields $\sum_j \alpha_{rj} h_j(G) \to (\int \lambda^{-1} e^{-\lambda}\, dG)/(1 - \int e^{-\lambda}\, dG) \ne (\int e^{-\lambda}\, dG)/(1 - \int e^{-\lambda}\, dG)$.
- **Formalization repair**: [`truncated_binomial_density_eq`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) uses $(-1)^{m-1}$, and [`exists_poly_approx_one_exp_neg`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) and [`truncatedPoisson_approx_zero_odds`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) approximate $1 \cdot e^{-\lambda}$ on $(\varepsilon, \infty)$ to recover $f_G(0)/(1 - f_G(0))$ and $f_G(0)$.

---

### 5. Laguerre $L^2$ Origin Cutoff, Truncated Employment Quotient, and Constrained EM M-Step Normalization Shift (Section 4.4, Examples 8–9, lines 644, 683 & Section 4.5, Algorithm 1, lines 740, 760, 763)

- **Source statement**:
  1. In Example 8 (line 644), the Laguerre expansion target is written as $u_\gamma(\lambda) = \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$ on $(0, \infty)$ without a cutoff near $\lambda = 0$. Because $u_\gamma(\lambda)^2 e^{-\lambda} \sim \lambda^{-2}$ as $\lambda \to 0^+$, the uncutoff function is neither bounded nor square-integrable against $e^{-\lambda}\, d\lambda$. Cutting off on $(\gamma, \infty)$ via $u_\gamma(\lambda) = \mathbf{1}_{\lambda > \gamma} \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$ makes $u_\gamma$ bounded and in $L^2((0, \infty), e^{-\lambda}\, d\lambda)$ while preserving the exact limit $\lim_{\gamma \to 0^+} \int p \lambda e^{-\lambda} u_\gamma(\lambda)\, dG = \eta_G = \int p\, dG$.
  2. In Example 9 (line 683), since $A_m = \sum_{k=1}^m \alpha_{mk} \tilde f_G(k) \to \eta_G / (1 - p_0)$ and $1 + B_m = 1 + \sum_{k=1}^m \alpha^*_{mk} \sum_{x=0}^k f_G(x, k) \to 1 / (1 - p_0)$ where $p_0 = \int e^{-\lambda}\, dG$, line 683 writes the product $A_m(1 + B_m) \to \eta_G / (1 - p_0)^2$ rather than the quotient $A_m / (1 + B_m) \to \eta_G$.
  3. In Section 4.5 and Algorithm 1 (lines 740 and 760), the constrained M-step maximizing $\sum_a M_a \log g(\theta_a)$ subject to $\sum_a g(\theta_a) = 1$ and $\sum_a \eta(\theta_a) g(\theta_a) = v$ is written $g(\theta_a) = M_a / (n + \gamma \eta(\theta_a))$ without displaying the constraint shift $-\gamma v$ in the denominator $n + \gamma(\eta(\theta_a) - v)$. In addition, line 763 writes $\ell(0) - \ell(\alpha) - \chi^2_{1,\alpha_0}$ in the multiplier update exponent, omitting the factor $1/2$ from lines 721 and 742 ($\frac{1}{2}\chi^2_\alpha$).
- **Counterexamples**: [`erratum_laguerre_unregularized_not_integrable`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) proves that $\lambda \mapsto (\lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2})^2 e^{-\lambda}$ is not integrable on $(0, \infty)$ for any $\gamma > 0$ whereas the cutoff $\mathbf{1}_{\lambda > \gamma} \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$ is uniformly bounded on $\mathbb{R}$; [`erratum_truncated_employment_product_vs_quotient`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) proves for every $\eta_G \ne 0$ and $0 < p_0 < 1$ that $(\eta_G/(1 - p_0))(1 + p_0/(1 - p_0)) \ne \eta_G$ whereas $(\eta_G/(1 - p_0))/(1 + p_0/(1 - p_0)) = \eta_G$; and [`erratum_constrained_mstep_unshifted_sum_ne_one`](Papers/arxiv_2607_07516/ErrataCounterexamples.lean) exhibits $m = 2$, $M = (1, 1)$, $n = 2$, $\eta = (0, 1)$, and active target $v = 1/4$, where no $\gamma \in \mathbb{R}$ makes $g_a = M_a / (n + \gamma \eta_a)$ satisfy both $\sum_a g_a = 1$ and $\sum_a \eta_a g_a = v$, whereas the shifted formula $M_a / (n + \gamma(\eta_a - v))$ at $\gamma = 8/3$ gives $g = (3/4, 1/4)$ satisfying both constraints.
- **Formalization repair**: [`employmentDampedTarget`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean), [`memLp_employmentDampedTarget`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean), and [`tendsto_integral_employmentDampedTarget`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) use the cutoff $\mathbf{1}_{\lambda > \gamma} \lambda^{-1} e^{\lambda - \gamma\lambda - \gamma\lambda^2}$ with limit $\eta_G = \int p\, dG$, and [`exists_weightedMarginal_approx_latentMean`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) approximates $\eta_G$ unconditionally for every probability measure $G$ on $(0, \infty) \times [0, 1]$; [`employmentZeroOddsTarget`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean), [`exists_truncatedStrataMarginal_approx_zero_odds`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean), [`exists_truncated_employment_approx_latentMean`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean), and [`truncated_employment_functional_recovery`](Papers/arxiv_2607_07516/IdentifiableFunctionals.lean) connect Example 9's quotient $A_m / (1 + B_m) \to \eta_G$ directly to the zero-truncated Poisson–Binomial model without density assumptions; [`constrainedMStep`](Papers/arxiv_2607_07516/PartialIdentificationEm.lean), [`sum_constrainedMStep_eq_one`](Papers/arxiv_2607_07516/PartialIdentificationEm.lean), and [`constrainedMStep_optimal`](Papers/arxiv_2607_07516/PartialIdentificationEm.lean) use the shifted denominator $n + \gamma(\eta_a - v)$ (`constrainedMStep_eq_shifted_denom`); and [`emPartiallyIdentifiedStep`](Papers/arxiv_2607_07516/PartialIdentificationEm.lean) formalizes the three-branch Algorithm 1 update parameterized by the log-likelihood drop threshold `crit` (`emPartiallyIdentifiedStep_fixed_logLik_diff`).
