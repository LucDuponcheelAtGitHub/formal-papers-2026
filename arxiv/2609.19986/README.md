# Revisiting the Brunner–Munzel Test from the Viewpoint of Local Linear Approximation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Makito Oku**, *Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation* (`arXiv:2609.19986`, submitted 25 September 2026), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*
- **Author(s)**: Makito Oku
- **Copyright**: Copyright © 2026 Makito Oku (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19986 (`arXiv:2609.19986v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All formalizable definitions, identities, variance derivations, rank/matrix equivalences, and worked examples across Sections 2–6 of `arXiv:2609.19986` (`main.tex`) are formalized. Empirical Monte Carlo simulation plots (Figure 7) and qualitative practitioner recommendations in Sections 1 and 7 are non-theorem prose outside formal theorem scope.
- **Formalization notes**: See [Formalization Notes](#formalization-notes) for a precision discrepancy in Section 3 (`main.tex`, line 240) between the two-tailed normal $p$-value threshold $p < 0.05$ and the rounded $z = 1.96$ confidence interval $I_3$, together with compiling counterexamples and a sharp repaired equivalence theorem.

## Module Map

| Module | Paper Section (`main.tex`) | Main Formalized Content |
| :--- | :--- | :--- |
| [`StochasticSuperiority.lean`](Papers/arxiv_2609_19986/StochasticSuperiority.lean) | Section 2 (lines 37–100) | Population stochastic superiority $\theta = P(X < Y) + \frac{1}{2}P(X = Y)$, tie-tolerant symmetry $\theta = 1/2 \iff P(X < Y) = P(Y < X)$, midrank Lebesgue–Stieltjes integral $\theta = \int F_x\,\mathrm{d}F_y$, continuous density integral (`eq_theta_int`), equal-median $\theta \ne 1/2$ and null-calibrated Gaussian mixture examples (Figs. 1–2), sample statistic $\hat{\theta}$ (`eq_theta_hat`), ROC AUC equivalence (Figs. 3–4), and non-transitivity witness on `ProbabilityMeasure ℝ` (Fig. 5). |
| [`MidranksAndMannWhitney.lean`](Papers/arxiv_2609_19986/MidranksAndMannWhitney.lean) | Section 2 (lines 102–150) | 1-based tie-adjusted in-group midranks $r_i^x, r_j^y$ and pooled midranks $R_i^x, R_j^y$, exact rank-sum identities, rank-difference identities $\sum_i H(y_j - x_i) = R_j^y - r_j^y$ (`eq_rank_diff`, Fig. 6), pooled rank-mean reformulation $\hat{\theta} = (\bar{R}_y - \bar{R}_x)/N + 1/2$ (`eq_theta_hat2`), exact finite-population without-replacement variance $\mathrm{Var}(R_y) = nm(N+1)/12$, and unequal-scale uniform counterexamples $\mathrm{Unif}(-1,1)$ vs $\mathrm{Unif}(-100,100)$. |
| [`BrunnerMunzelTest.lean`](Papers/arxiv_2609_19986/BrunnerMunzelTest.lean) | Section 2 (lines 151–197) | Brunner–Munzel variance estimator $s^2 = s_x^2/(nm^2) + s_y^2/(n^2m)$ (`eq_bm_var`, `eq_sx`, `eq_sy`), complete-separation vanishing, test statistic $W$ (`eq_w`), Satterthwaite degrees of freedom $\nu$ (`eq_df`) with $\min(n-1, m-1) \le \nu \le n+m-2$, two-tailed Student-$t$ $p$-value (`eq_p`), direct linear confidence interval $I_1$ (`eq_ci`) with overshoot witness, logit confidence interval $I_2 \subseteq (0, 1)$ for $0 < \hat{\theta} < 1$ (`eq_ci2`), and finite-sample level validity of the studentized permutation BM test. |
| [`CSquaredTest.lean`](Papers/arxiv_2609_19986/CSquaredTest.lean) | Section 3 (lines 198–217) | Cross-group tie count $t_{xy}$, both equivalent algebraic forms of the Brunner–Konietschke variance estimator $\tilde{s}^2$ (`eq_s2_tilde`), exact finite-sample unbiasedness $\mathbb{E}[\tilde{s}^2] = \mathrm{Var}(\hat{\theta})$ under arbitrary independent Borel laws for $n, m \ge 2$, sharp deterministic range $0 \le \tilde{s}^2 \le \hat{\theta}(1-\hat{\theta})/(\min(n,m)-1)$ for $n, m \ge 2$, and boundary attainment witnesses. |
| [`CSquaredInference.lean`](Papers/arxiv_2609_19986/CSquaredInference.lean) | Section 3 (lines 219–244) | Schüürhuis–Konietschke–Brunner $C^2$ and $C$ statistics (`eq_c2`, `eq_c`), $\tilde{s} = 0 \mapsto \min(n, m)$ fallback, two-tailed standard-normal $p$-value (`eq_p_c2`), quadratic score-inversion confidence interval $I_3 \subseteq [0, 1]$ ($n, m \ge 2$, $0 < \hat{\theta} < 1$, `eq_ci3`), repaired $p$-value / confidence interval equivalence, and two compiling counterexamples to line 240. |
| [`LocalLinearApproximation.lean`](Papers/arxiv_2609_19986/LocalLinearApproximation.lean) | Section 4 (lines 246–275) | One-sample and two-sample local linear approximation (LLA) variance functionals (`eq_lla`, `eq_lla2`), exact global variance recovery for additive statistics, Efron–Stein variance inequality with a non-additive Rademacher product witness separating point-evaluated LLA from $\mathrm{Var}(T)$, sample-mean and mean-difference specializations, and unbiasedness of Bessel's sample variance and Welch's variance estimator. |
| [`MatrixInterpretation.lean`](Papers/arxiv_2609_19986/MatrixInterpretation.lean) | Section 5 (lines 276–329) | Pairwise dominance matrix $A_{ij} = H(y_j - x_i)$, total positivity of order 2 and entry non-dependence witness, matrix-mean formula for $\hat{\theta}$ (`eq_theta_hat3`), row and column sums $r_i, c_j$ and Figure 9 witness, single-observation resampling variance of $\hat{\theta}$, and exact algebraic equivalence between the LLA variance estimator and the rank-based Brunner–Munzel variance estimator $s^2$ and statistic $W$ (`eq_bm_var2`, `eq_sx2`, `eq_sy2`). |
| [`JackknifeComparison.lean`](Papers/arxiv_2609_19986/JackknifeComparison.lean) | Section 6 (lines 330–400) | One-sample Quenouille–Tukey pseudo-values $t_i$, sample-mean recovery, jackknife bias-corrected estimator $\hat{\theta}'$, variance equivalence (`eq_jacvar_l4`–`eq_jacvar_l5`), two-sample Arvesen leave-one-out replicates and pseudo-values $t_i^x = r_i / m$ and $t_j^y = c_j / n$, jackknife invariance $\hat{\theta}' = \hat{\theta}$, Arvesen independent-pseudo-value variance formula (`eq_bm_jacvar`), and law-of-total-variance decomposition showing $\mathrm{Var}(r_1) \ge \mathbb{E}[\mathrm{Var}(r_1 \mid Y)]$ with strict inequality. |

## Formalization Notes

Source paper: Makito Oku, *Revisiting the Brunner-Munzel test from the viewpoint of local linear approximation*, `arXiv:2609.19986` (`main.tex`).

### 1. Compatibility between $p < 0.05$ and $1/2 \notin I_3$ in Section 3 (`main.tex`, line 240)

### Compiled source statement
In Section 3 (`main.tex`, lines 235–240, ), the 95% confidence interval $I_3$ associated with the $C^2$ test is defined for $0 < \hat{\theta} < 1$ by
$$I_3 = \frac{2\hat{\theta} + a \mp \sqrt{a^2 + 4a\hat{\theta}(1-\hat{\theta})}}{2(1+a)}, \qquad a = 1.96^2 \frac{\tilde{s}^2}{\hat{\theta}(1-\hat{\theta})},$$
where $p = 2S(|C|)$ is the two-tailed standard-normal $p$-value (, line 231), and line 223 recommends setting $C^2 = \min(n, m)$ when $\tilde{s} = 0$. Line 240 states:
> Moreover, $p < 0.05 \Leftrightarrow 1/2 \notin I_3$ is guaranteed, too.

### Mathematical discrepancy
For $\tilde{s}^2 > 0$ and $0 < \hat{\theta} < 1$, quadratic score inversion (`half_notMem_cSquaredConfIntAt_iff` in `CSquaredInference.lean`) yields the exact equivalence
$$\frac{1}{2} \notin I_3 \iff C^2 > 1.96^2 = 3.8416,$$
whereas the two-tailed standard-normal $p$-value satisfies
$$p = 2\bigl(1 - \Phi(|C|)\bigr) < 0.05 \iff |C| > \Phi^{-1}(0.975) \approx 1.9599639845 \iff C^2 > \Phi^{-1}(0.975)^2 \approx 3.8414588207.$$
Because the rounded critical value $1.96$ strictly exceeds $\Phi^{-1}(0.975)$, there is a narrow open interval $\Phi^{-1}(0.975)^2 < C^2 < 1.96^2$ in which $p < 0.05$ holds simultaneously with $1/2 \in I_3$. In addition, when $\tilde{s}^2 = 0$ and $0 < \hat{\theta} < 1$, the formula for $a$ in  gives $a = 0$ and $I_3 = \{\hat{\theta}\}$; at $\hat{\theta} = 1/2$, $I_3 = \{1/2\} \ni 1/2$ even though the line-223 convention $C^2 = \min(n, m)$ gives $p = 2S(\sqrt{\min(n, m)}) < 0.05$ whenever $\min(n, m) \ge 4$ (and in particular for $\min(n, m) \ge 15$).

### Compiling counterexamples
Both failure modes are formalized on concrete samples satisfying $\min(n, m) \ge 15$ and $0 < \hat{\theta} < 1$ in [`CSquaredInference.lean`](Papers/arxiv_2609_19986/CSquaredInference.lean):

1. **`Papers.arxiv_2609_19986.counterexample_cSquared_posVar_noTies_pValue_vs_confInt`**: $n = 48$, $m = 49$ ($\min(n, m) = 48 \ge 15$), zero ties ($x_i = -1$ for $i < 20$ and $x_i = 1$ for $i \ge 20$; $y_j = -2$ for $j < 6$ and $y_j = 0$ for $j \ge 6$), giving $\hat{\theta} = 215/588 \in (0, 1)$, $\tilde{s}^2 = 141685/32499936 > 0$, and
   $$C^2 = \frac{109410971}{28480662} \approx 3.841588057 \in \bigl(\Phi^{-1}(0.975)^2,\; 1.96^2\bigr),$$
   for which $p < 0.05$ while $1/2 \in I_3$.
2. **`Papers.arxiv_2609_19986.counterexample_cSquared_fallback_tie_pValue_vs_confInt`**: $n = m = 15$ with $x_i = y_j = 0$ for all $i, j$, giving $\hat{\theta} = 1/2 \in (0, 1)$, $\tilde{s}^2 = 0$, $I_3 = \{1/2\} \ni 1/2$, and under $C^2 = \min(15, 15) = 15$, $p = 2S(\sqrt{15}) < 0.05$.

### Sharp repair
Assuming $\tilde{s}^2 > 0$ (and $0 < \hat{\theta} < 1$) and replacing the rounded constant $1.96$ in $a$ by the exact standard-normal quantile $z_{0.975} = \Phi^{-1}(0.975)$ restores the exact equivalence $p < 0.05 \iff 1/2 \notin I_3(\Phi^{-1}(0.975))$, proved at arbitrary level $\alpha \in (0, 1)$ in `Papers.arxiv_2609_19986.cSquaredPValue_lt_iff_half_notMem_cSquaredConfIntAt` and specialized to $\alpha = 0.05$ in `Papers.arxiv_2609_19986.cSquaredPValue_lt_pointZeroFive_iff_repaired`.
