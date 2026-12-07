# Formalization of Doumas & Spektor (`arXiv:2602.18184v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count Data* (`arXiv:2602.18184v2`, compiled source `paper_corrected_final_version.tex`).

## Formalization Notes

### Statement and Formalization notes: `arXiv:2602.18184v2`

This note documents discrepancies and boundary clarifications identified during Lean 4 formalization of Aristides V. Doumas and S. Spektor, *Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count Data* (`arXiv:2602.18184v2`, compiled source `paper_corrected_final_version.tex`). All counterexamples, refutations, and adjusted formulations below are formally proved in `namespace Papers.arxiv_2602_18184` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Importantly, **all headline inequalities of the paper hold unconditionally** once the intermediate proof steps and boundary hypotheses are corrected as detailed below; in particular, Theorem 4.3 (`thm:bernstein_dep`) is proved unconditionally in `PoissonGammaBernstein.lean` (`bernstein_poisson_gamma_dep`).

---

### 1. Figure 2 Caption: Overdispersion Index Formula and Fixed-`p` Asymptotics

- **Source location**: `paper_corrected_final_version.tex:329–330` (`fig:overdispersion` caption).
- **Source statement**: States $\mathrm{Var}(X)/\mathbb{E}[X] = 1 + (1 - p)/(r p)$ and asserts that $1/r$ decay confirms convergence to Poisson behavior as $r \to \infty$ (with fixed $p \in \{0.3, 0.5, 0.7\}$ plotted in `p2.png`).
- **Note**: For $X \sim \mathrm{NB}(r, p)$ (`r > 0`, `0 < p < 1`) with $\mathbb{E}[X] = r(1-p)/p$ and $\mathrm{Var}(X) = r(1-p)/p^2$, the ratio cancels `r`:
  $$\frac{\mathrm{Var}(X)}{\mathbb{E}[X]} = 1 + \frac{1 - p}{p} = \frac{1}{p}.$$
  Holding $p \in (0, 1)$ fixed, the overdispersion index is constant in $r$ and does not converge to $1$ as $r \to \infty$.
- **Formal refutations (`IndependentBounds.lean`)**:
  - `Papers.arxiv_2602_18184.disproof_nb_overdispersion_fig2` (explicit counterexample at $r = 2, p = 1/2$).
  - `Papers.arxiv_2602_18184.not_nb_overdispersion_fig2` (universal negation for `0 < r`, `0 < p < 1`).
  - `Papers.arxiv_2602_18184.not_tendsto_nb_overdispersion_atTop` (negation of `Tendsto ... atTop (𝓝 1)` for fixed `0 < p < 1`).
- **Adjusted formulation (`IndependentBounds.lean`)**:
  - `nb_overdispersion_eq`, `nb_overdispersion_eq_inv`: exact fixed-`p` formula `1 + (1 - p) / p = p⁻¹`.
  - `nb_overdispersion_tweedie_eq`, `tendsto_nb_overdispersion_tweedie_atTop`: holding the NB2 mean $\mu > 0$ fixed and setting $p(r) = r / (r + \mu)$ gives $\mathrm{Var}(X)/\mathbb{E}[X] = 1 + \mu / r \to 1$ as $r \to \infty$ (matching `rem:tweedie`, `tendsto_nb_tweedie_variance_atTop`, and `tendsto_nb_tweedie_mgfFactor_atTop`).

---

### 2. Section 4.2 (`eq:pcond` and Jensen Step): Failure of the Intermediate Conditional Bound

- **Source location**: `paper_corrected_final_version.tex:478–480` (`eq:pcond`), `L503–507` (proof), `L545–546` (`rem:sharpness`).
- **Source statement**: In the union-bound split $\mathbb{P}(\max_{1 \le k \le n} |S_k| \ge \lambda) \le \mathbb{P}_{\mathrm{cond}}(\lambda) + \mathbb{P}_{\mathrm{mix}}(\lambda)$, `eq:pcond` states
  $$\mathbb{P}_{\mathrm{cond}}(\lambda) := \mathbb{P}\!\left(\max_{1\le k\le n}\left|\sum_{i=1}^k Y_i\right| \ge \frac{\lambda}{2}\right) \le 2\exp\!\left(-\frac{\lambda^2/16}{\alpha\Theta_n/\beta + \lambda/6}\right),$$
  and `L506` derives it by integrating the conditional Poisson bound $2\exp(-(\lambda^2/8)/(\Lambda\Theta_n + \lambda/6))$ over $\Lambda \sim \mathrm{Gamma}(\alpha, \beta)$ via Jensen's inequality.
- **Note**:
  1. For $A > 0$, $B \ge 0$, $\Theta > 0$, the function $x \mapsto \exp(-A / (\Theta x + B))$ has positive second derivative whenever $\Theta x + B < A/2$, so it is **strictly convex** (not concave) on that interval (`strictConvexOn_exp_neg_div`); Jensen's inequality therefore runs in the opposite direction there.
  2. The standalone inequality `eq:pcond` is false in general: at $n = 1$, $\alpha = 1$, $\beta = 1$, $\theta_0 = 10$, $\lambda = 170$, the exact conditional probability exceeds $2\exp(-(\lambda^2/16)/(\alpha\Theta_n/\beta + \lambda/6))$.
- **Formal refutations (`BernsteinErrata.lean`)**:
  - `Papers.arxiv_2602_18184.strictConvexOn_exp_neg_div` (strict convexity on `{x : ℝ | 0 ≤ x ∧ Θ * x + B < A / 2}`).
  - `Papers.arxiv_2602_18184.disproof_pcond_bound` (counterexample on canonical `poissonGammaJointMeasure 1 1 (fun _ ↦ 10)` at $\lambda = 170$).
  - `Papers.arxiv_2602_18184.not_eq_pcond_universal` (universal negation under all standing model hypotheses).
- **Adjusted formulations & unconditional Theorem 4.3 (`BernsteinErrata.lean`, `PoissonGammaBernstein.lean`)**:
  - `pcond_mgf_repair`: integrating the conditional Poisson Doob exponential bound `poisson_sum_max_ge_le_mgf` against the Gamma MGF yields the exact finite-sample bound $2 \exp(-s\lambda/2) (1 - \Theta_n \phi(s)/\beta)^{-\alpha}$ for $\Theta_n \phi(s) < \beta$.
  - `pcond_truncation_repair`: restricting to the bounded mixing event $\Lambda \le c$ gives the valid conditional Bernstein bound $2\exp(-(\lambda^2/8)/(c \Theta_n + \lambda/6))$.
  - `bernstein_poisson_gamma_dep_tight`, `bernstein_poisson_gamma_dep`: choosing a carefully calibrated exponential tilt $s = \min(s_1, s_c)$ in `pcond_mgf_repair` shows that the **joint headline inequality** `eq:bernstein_dep` of Theorem 4.3 (`2 exp(-E1) + 2 exp(-E2)`) holds unconditionally without any Jensen step on the conditional bound.

---

### 3. Section 4.2 (`L513`): Gamma Sub-Exponential Tail Constant

- **Source location**: `paper_corrected_final_version.tex:513` (proof of Theorem 4.3, "Bounding $\mathbb{P}_{\mathrm{mix}}(\lambda)$").
- **Source statement**: Claims $\mathbb{P}(|\Lambda - \alpha/\beta| \ge u) \le 2\exp(-\min\{\beta^2 u^2/(2\alpha), \beta u/2\})$ for $\Lambda \sim \mathrm{Gamma}(\alpha, \beta)$ and $u > 0$.
- **Note**: The Gamma distribution is sub-gamma with variance parameter $\nu_\Lambda^2 = \alpha/\beta^2$ and scale parameter $b_\Lambda = 1/\beta$, whose right-tail rate satisfies $\alpha \cdot \mathrm{subGammaRate}(\beta u/\alpha) \ge \min(\beta^2 u^2 / (8\alpha), \beta u / 2)$ (matching the standard sub-gamma/Bernstein bound $\beta^2 u^2 / (2(\alpha + \beta u))$). The quadratic denominator `2α` is too small by a factor of `4`. Notably, substituting $u = \lambda/(2M)$ into the corrected `8α` formula yields $\lambda^2 \beta^2 / (32 M^2 \alpha)$, which already matches `eq:pmix` (`L487`) in Theorem 4.3.
- **Formal refutations (`BernsteinErrata.lean`)**:
  - `Papers.arxiv_2602_18184.disproof_gamma_subexp_claim_L513` (explicit lower-tail counterexample at $\alpha = 40$, $\beta = 40$, $u = 1$).
  - `Papers.arxiv_2602_18184.not_gamma_subexp_claim_L513` (universal negation across all `0 < α, 0 < β, 0 < u`).
- **Adjusted formulations (`BernsteinErrata.lean`, `PoissonGammaBernstein.lean`)**:
  - `gamma_subexp_sharp_repair`: $\mathbb{P}(|\Lambda - \alpha/\beta| \ge u) \le 2\exp(-\min\{\beta^2 u^2/(8\alpha), \beta u/2\})$.
  - `gamma_subexp_bernstein_repair`: $\mathbb{P}(|\Lambda - \alpha/\beta| \ge u) \le 2\exp(-\beta^2 u^2 / (2(\alpha + \beta u)))$.
  - `pmix_gamma_tail_bound`, `pmix_gamma_tail_bound_tight`: confirms `eq:pmix` at $u = \lambda/(2M)$.

---

### 4. Proposition 5.1 (`prop:amplification`): Strict Amplification Condition

- **Source location**: `paper_corrected_final_version.tex:635` (`prop:amplification`).
- **Source statement**: Asserts strict inequality $\mathbb{E}[\max_{1\le k\le n} |S_k^{(\mathrm{dep})}|] > \mathbb{E}[\max_{1\le k\le n} |S_k^{(\mathrm{indep})}|]$ "when $n \ge 2$ and $\theta_i$ are not all equal."
- **Note**: Unequal weights with $n \ge 2$ do not suffice for strict amplification if only one coordinate weight is strictly positive: for $n = 2$ and $\theta = (1, 0)$ ($\theta_0 \ne \theta_1$), the second coordinate vanishes almost surely in both models and exact equality holds. Conversely, non-equality of the weights is unnecessary when at least two weights are positive: strict inequality holds even for constant positive weights $\theta_0 = \theta_1 > 0$.
- **Formal refutation (`Amplification.lean`, `SurveillanceApplications.lean`)**:
  - `Papers.arxiv_2602_18184.amplification_eq_at_theta_one_zero` (proves exact equality for $n = 2$ and $\theta = ![1, 0]$ across arbitrary $\alpha, \beta > 0$).
  - `Papers.arxiv_2602_18184.not_amplification_strict_of_ne_weights` (explicitly constructs canonical probability spaces with $\alpha = \beta = 1$, $n = 2$, $\theta = ![1, 0]$, $\theta_0 \ne \theta_1$, where strict inequality fails).
- **Adjusted formulation (`Amplification.lean`)**:
  - `amplification_under_gamma_mixing_strict`, `amplification_under_gamma_mixing_strict_of_pos`, `amplification_under_gamma_mixing_of_moments_strict`: establish strict amplification whenever there exist two coordinates `i₀ < m₁` with strictly positive weights `0 < θ i₀` and `0 < θ m₁` (regardless of whether the positive weights are equal or distinct).

## Source & Attribution

- **Title**: *Kolmogorov-Type Maximal Inequalities for Independent and Dependent Negative Binomial Random Variables: Sharp Bounds, Sub-Exponential Refinements, and Applications to Overdispersed Count Data*
- **Author(s)**: Aristides V. Doumas, S. Spektor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2602.18184 (`arXiv:2602.18184v2`); arXiv math.ST (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal theorems, definitions, counterexamples, repairs, and finite-sample application guarantees are proved inside `namespace Papers.arxiv_2602_18184` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s.

- **Discrepancies & repairs (`## Formalization Notes`)**: Every headline result in the paper (`lem:markov_deviation`, `lem:kolmogorov_indep`, `cor:kolmogorov_tweedie`, `thm:kolmogorov_dep`, `thm:bernstein_dep`, `prop:amplification`) holds and is formalized unconditionally—in particular, Theorem 4.3 (`thm:bernstein_dep`) is proved unconditionally via an integrated Bennett-MGF tilt optimization bypassing the invalid intermediate Jensen step. Four local statement/proof discrepancies identified during formalization (Figure 2 caption's overdispersion index formula, the standalone `eq:pcond` conditional bound and Jensen convexity reversal, the proof-line 513 Gamma sub-exponential quadratic constant, and Proposition 5.1's strict-inequality condition) are proved via explicit counterexamples and amended in [Formalization Notes](#formalization-notes). For Proposition 5.1 (`prop:amplification`), the informal variance-matching notation $\mathrm{Var}(X_i^{(\mathrm{dep})}) \approx \mathrm{Var}(X_i^{(\mathrm{indep})})$ (alluding to the numerical rounding in Section 5.1) is formalized as exact first- and second-moment matching (`amplification_under_gamma_mixing_of_eq_moments`).
- **Empirical Monte Carlo outputs & plots**: Tables and figures reporting finite-sample simulated draws (`Table 2` Monte Carlo columns over 2,000 replications, `Figures 3, 5–8`, and the 5,000-replication 95th percentile / 47% efficiency in `Section 6`) summarize empirical simulation runs rather than mathematical theorems; `Figures 1, 4` are theoretical curves corresponding to the formalized NB2 variance identity and Kolmogorov bounds (`nb_tweedie_variance_eq`, `kolmogorov_nb_indep`, `kolmogorov_poisson_gamma_dep`, `compControlLimitIndep_bounds`, `compControlLimitDep_bounds`). All exact analytical quantities, variance totals, control-limit enclosures, and finite-sample coverage guarantees underlying `Section 5.1` and `Section 6` are formalized exactly.

## Module Map

| Module | Source Sections / Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2602_18184/Defs.lean) | §§2–4 model setup | `nbMean`, `nbVariance`, `tweedieDispersion`, `tweedieVariance`, `tweedieControlLimit`, `sampleMean`, `centeredPartialSum`, `maxAbsPartialSum`, `poissonProdKernel`, `poissonGammaJointMeasure`, `HasPoissonGammaLaw` |
| [`IndependentBounds.lean`](Papers/arxiv_2602_18184/IndependentBounds.lean) | §2–3, `lem:markov_deviation`, `rem:tweedie`, `fig:overdispersion`, `lem:kolmogorov_indep`, `cor:kolmogorov_tweedie` | `nb_tweedie_variance_eq`, `disproof_nb_overdispersion_fig2`, `not_nb_overdispersion_fig2`, `not_tendsto_nb_overdispersion_atTop`, `nb_overdispersion_tweedie_eq`, `tendsto_nb_overdispersion_tweedie_atTop`, `tendsto_nb_tweedie_mgfFactor_atTop`, `markov_deviation_nb_sampleMean`, `kolmogorov_maximal_real`, `kolmogorov_nb_indep`, `kolmogorov_tweedie_control_limit`, `kolmogorov_tweedie_control_limit_nb2` |
| [`PoissonGammaMoments.lean`](Papers/arxiv_2602_18184/PoissonGammaMoments.lean) | §4.1, `eq:decomp`, `thm:kolmogorov_dep` | `hasLaw_coord_of_hasPoissonGammaLaw`, `covariance_coord_of_hasPoissonGammaLaw`, `correlation_coord_of_hasPoissonGammaLaw`, `centeredPartialSum_poissonGamma_decomp`, `prefixWeightSum`, `totalWeightSum`, `maxPrefixWeightSum_eq_totalWeightSum`, `kolmogorov_poisson_gamma_dep` |
| [`BernsteinErrata.lean`](Papers/arxiv_2602_18184/BernsteinErrata.lean) | §4.2, `eq:pcond`, L506, L513 | `subGammaRate_ge_min_quad_linear`, `bennettPhi_le_bernstein`, `strictConvexOn_exp_neg_div`, `disproof_pcond_bound`, `not_eq_pcond_universal`, `disproof_gamma_subexp_claim_L513`, `not_gamma_subexp_claim_L513`, `gamma_subexp_sharp_repair`, `gamma_subexp_bernstein_repair`, `pcond_mgf_repair`, `pcond_truncation_repair` |
| [`PoissonGammaBernstein.lean`](Papers/arxiv_2602_18184/PoissonGammaBernstein.lean) | §4.2, `eq:pmix`, `thm:bernstein_dep` | `gamma_right_tail_subexp_le`, `gamma_left_tail_subexp_le`, `pmix_gamma_tail_bound_tight`, `pmix_gamma_tail_bound`, `bernstein_poisson_gamma_dep_tight`, `bernstein_poisson_gamma_dep` |
| [`Amplification.lean`](Papers/arxiv_2602_18184/Amplification.lean) | §5.3, `prop:amplification` | `moment_matched_nb_law_eq`, `prefixAbsMax`, `maxAbsPartialSum_supermodular`, `amplification_under_gamma_mixing`, `amplification_under_gamma_mixing_strict`, `amplification_under_gamma_mixing_strict_of_pos`, `amplification_under_gamma_mixing_of_eq_moments`, `amplification_eq_at_theta_one_zero` |
| [`SurveillanceApplications.lean`](Papers/arxiv_2602_18184/SurveillanceApplications.lean) | §§5.1, 6, Table 2 | `compMeanSum_eq`, `compVarSum_eq`, `compMeanKappa_eq`, `compControlLimitIndep_bounds`, `compControlLimitDep_bounds`, `compDepKolmogorov_le`, `covidTotalCumMean_eq`, `covidTweedieVariance_eq`, `covidControlLimit05_bounds`, `covidControlLimit01_bounds`, `covidSurveillance_control05`, `covidSurveillance_control01`, `hasJointWitness_all_theorems`, `not_amplification_strict_of_ne_weights` |
| [`Papers/arxiv-2602.18184.lean`](Papers/arxiv_2602_18184/) | Root export | Re-exports all seven modules |

## Canonical Upstream Carriers Reused

- Negative Binomial distributions, moments, and MGFs: `TauCeti.Probability.Distributions.NegativeBinomial.{Basic,Transforms}` (`negativeBinomialMeasure`).
- Gamma, Poisson, and Poisson–Gamma mixture laws: `TauCeti.Probability.Distributions.Gamma.{Basic,Poisson,PDF}` (`gammaMeasure`, `gammaPDFReal`, `bind_gammaMeasure_poissonMeasure_mul_toNNReal`) and `TauCeti.Probability.Distributions.Poisson.{Basic,Measurability,Quantile,StochasticOrder}` (`poissonMeasure`).
- Quantile coupling, unit uniform measure, and Euclidean Kolmogorov maximal inequality: `TauCeti.Probability.Quantile`, `TauCeti.Probability.StochasticOrder`, `PaperLib.Probability.Copula.Measure` (`unitUniformMeasure`), and `PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries` (`measureReal_exists_le_norm_sum_range_le`).
- Sub-gamma and Bennett concentration bounds: `PaperLib.Probability.Concentration.{SubGamma,Bennett}` (`hasSubGammaMGF_sub_gammaMeasure`, `hasSubGammaMGF_const_sub_gammaMeasure`, `hasTwoSidedSubGammaMGF_sub_gammaMeasure`, `bennettPhi`, `mgf_sub_poissonMeasure`).
