# Formalization of *The true detection probability versus the subjective detection probability of a uniformly optimal search plan* (`arXiv:2601.00350v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record seven mathematical statement and calculation discrepancies identified while
formalizing Liang Hong, *"The true detection probability versus the subjective detection probability
of a uniformly optimal search plan"* (`arXiv:2601.00350v1`, `TrueVsSubjective_optimalsearch_Arvix_v1.tex`,
lines 1–1080), together with the benign measure-theoretic hypotheses and canonical-plan
distinctions documented in Section 8. In each discrepancy, the qualitative insight of the paper is
preserved, and the Lean 4 modules formalize both a concrete counterexample satisfying the paper's
standing assumptions and the corresponding amended statement.

---

### 1. Section 3.1, Remark after Theorem 3.1 (`lines 362–402`)

- **Source location (`arXiv:2601.00350v1`)**: Section 3.1.1, Remark following Theorem 3.1
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, lines 374–402).
- **Note**: For $X = \{1, 2\}$, $x_0 = 1$, $\pi(1) = \pi(2) = 1/2$, $d(1, y) = 1 - e^{-y}$,
  and $d(2, y) = 1 - e^{-2y}$, we have $q_1(0) = 1/2$ and $q_2(0) = 1$:
  1. For $\lambda \in [1/2, 1)$ (corresponding to small positive budgets $0 < E(t) \le \frac{1}{2}\ln 2$),
     cell $1$ is inactive ($q_1^{-1}(\lambda) = 0$) and all effort goes to cell $2$
     ($\varphi^\star(1, t) = 0$, $\varphi^\star(2, t) = E(t)$), whereas lines 384–390 apply the
     two-cell active formula $\frac{2}{3}E(t) - \frac{1}{3}\ln 2$ (which is negative for
     $E(t) < \frac{1}{2}\ln 2$) across all $t \ge 0$.
  2. In the full-support regime $E(t) > \frac{1}{2}\ln 2$, line 395 includes the leading factor
     $\frac{1}{2}$ and is algebraically exact
     ($\frac{1}{2}e^{-(\frac{2}{3}E(t) - \frac{1}{3}\ln 2)} = 2^{-2/3} e^{-\frac{2}{3}E(t)}$),
     whereas on line 399 (where there is no leading $\frac{1}{2}$ factor) expanding
     $e^{-(\frac{2}{3}E(t) - \frac{1}{3}\ln 2)} = e^{\frac{1}{3}\ln 2} e^{-\frac{2}{3}E(t)}$ gives
     $2^{+1/3} e^{-\frac{2}{3}E(t)}$ rather than $2^{-2/3} e^{-\frac{2}{3}E(t)}$. Consequently,
     $$P[\varphi^\star(\cdot, t)] = 1 - \frac{3}{4}\,2^{1/3} e^{-\frac{2}{3}E(t)}, \qquad P^{\#}[\varphi^\star(\cdot, t)] = 1 - 2^{1/3} e^{-\frac{2}{3}E(t)},$$
     so $P^{\#}[\varphi^\star(\cdot, t)] < P[\varphi^\star(\cdot, t)]$ for **every** $t > 0$
     (the opposite direction of line 399's `>`).
  3. Line 402 asserts the strict mean-time inequality $\mu(\varphi^\star) < \mu^{\#}(\varphi^\star)$
     without a finiteness condition on the cumulative effort schedule $E$, even though the improper
     integrals defining $\mu(\varphi^\star)$ and $\mu^{\#}(\varphi^\star)$ may equal $+\infty$. For
     slow or bounded schedules such as $E(t) = 1 - e^{-t}$,
     $\mu(\varphi^\star) = \mu^{\#}(\varphi^\star) = +\infty$. Across all schedules $E$,
     $\mu(\varphi^\star) \le \mu^{\#}(\varphi^\star)$ holds unconditionally, and
     $\mu(\varphi^\star) < \mu^{\#}(\varphi^\star)$ holds if and only if $\mu(\varphi^\star) < +\infty$.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2601_00350/DiscreteEquality.lean`):
  - Counterexamples to the unthresholded allocation formula and unconditional strict mean-time
    inequality:
    `Papers.arxiv_2601_00350.rem31_waterFillingPlan_div_four_ne_formula`
    (on $E(t) = t/4$ at $t = 1$),
    `Papers.arxiv_2601_00350.rem31_meanTime_eq_top_bounded`
    (on $E(t) = 1 - e^{-t}$).
  - Repaired piecewise formulas, universal strict inequality $P^{\#} < P$ for all $t > 0$,
    separation $P \ne P^{\#}$, and unconditional $\le$ / sharp $\leftrightarrow$ mean-time theorems:
    `Papers.arxiv_2601_00350.rem31_waterFillingPlan_of_le`,
    `Papers.arxiv_2601_00350.rem31_waterFillingPlan_of_lt`,
    `Papers.arxiv_2601_00350.rem31_trueDetectionProb_of_lt`,
    `Papers.arxiv_2601_00350.rem31_subjectiveDetectionProb_of_lt`,
    `Papers.arxiv_2601_00350.rem31_trueDetectionProb_lt_subjectiveDetectionProb`,
    `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_le_trueMeanTime`,
    `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime_iff`,
    `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime`,
    `Papers.arxiv_2601_00350.rem31_subjectiveMeanTime_lt_trueMeanTime_id`.

---

### 2. Section 3.1, Remark after Theorem 3.2 (`lines 509–546`)

- **Source location (`arXiv:2601.00350v1`)**: Section 3.1.2, Remark following Theorem 3.2
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, lines 520–546).
- **Note**: On $X = (a, b)$ ($0 < a < x_0 < b$) with uniform density $\pi(x) = \frac{1}{b-a}$
  and non-homogeneous detection $d(x, y) = 1 - e^{-xy}$, line 514 computes
  $q_x(y) = \frac{x}{b-a}e^{-xy}$, so the initial marginal return threshold is
  $q_x(0) = \frac{x}{b-a}$ rather than $\frac{1}{b-a}$ (lines 523 and 533). The entire interval
  $(a, b)$ is active if and only if $0 < Q^{-1}(E(t)) \le \frac{a}{b-a}$, i.e.
  $E(t) \ge \frac{1}{2}(\ln(b/a))^2$. Below this threshold, at the logarithmic mean
  $x_0 = \frac{b-a}{\ln(b/a)} \in (a, b)$ where $\ln(b/a) = (b-a)/x_0$, small positive budgets
  $0 < E(t) \le \frac{1}{2}(\ln(b/x_0))^2$ assign effort only to $(x_0, b)$, giving
  $P^{\#}[\varphi^\star(\cdot, t)] = 0 < P[\varphi^\star(\cdot, t)]$ and hence
  $P[\varphi^\star(\cdot, t)] \ne P^{\#}[\varphi^\star(\cdot, t)]$ despite $\ln(b/a) = (b-a)/x_0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2601_00350/ContinuousEquality.lean`):
  - Counterexample at the logarithmic mean $a = 1$, $b = e$, $x_0 = e - 1$:
    `Papers.arxiv_2601_00350.rem32_counterexample_logMean`.
  - Repaired $q_x^{-1}(\lambda)$ threshold and full-support equivalence
    ($E(t) \ge \frac{1}{2}(\ln(b/a))^2$):
    `Papers.arxiv_2601_00350.rem32_invMarginalReturn_of_lt`,
    `Papers.arxiv_2601_00350.rem32_invMarginalReturn_of_le`,
    `Papers.arxiv_2601_00350.rem32_waterFillingPlan_of_fullSupport`,
    `Papers.arxiv_2601_00350.rem32_subjectiveDetectionProb_of_fullSupport`,
    `Papers.arxiv_2601_00350.rem32_trueDetectionProb_of_fullSupport`,
    `Papers.arxiv_2601_00350.rem32_subjectiveDetectionProb_ne_trueDetectionProb_iff`.

---

### 3. Section 3.2, Example 3 (`line 661`)

- **Source location (`arXiv:2601.00350v1`)**: Section 3.2, Example 3
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, line 661).
- **Note**: From the paper's exact formulas on lines 651 and 659,
  $$P[\varphi^\star(\cdot, t)] - P^{\#}[\varphi^\star(\cdot, t)] = \left(\sqrt{\frac{1-p}{p}} - 2\sqrt{p(1-p)}\right)e^{-E(t)/2} = \sqrt{\frac{1-p}{p}}(1 - 2p)e^{-E(t)/2}.$$
  For $p \in (1/2, 1)$, we have $1 - 2p < 0$ and thus $P[\varphi^\star(\cdot, t)] < P^{\#}[\varphi^\star(\cdot, t)]$,
  so $P[\varphi^\star(\cdot, t)] \ge P^{\#}[\varphi^\star(\cdot, t)]$ holds if and only if
  $p \le 1/2$ (rather than $p \ge 1/2$ on line 661). Equality still holds if and only if $p = 1/2$,
  so the main conclusion $P[\varphi^\star(\cdot, t)] \ne P^{\#}[\varphi^\star(\cdot, t)]$ for all
  $t > 0$ when $p > 1/2$ remains valid.
- **Lean counterexample & amended statements** (`Papers/arxiv_2601_00350/Separation.lean`):
  - Concrete counterexample at $p = 3/4$ and $E(t) = \ln 3 + 1 + t$:
    `Papers.arxiv_2601_00350.ex3_counterexample_three_fourths`.
  - Repaired equivalence across $p \in (0, 1)$ and strict inequality for $p \in (1/2, 1)$:
    `Papers.arxiv_2601_00350.ex3_trueDetectionProb_le_subjectiveDetectionProb_iff`,
    `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_eq_trueDetectionProb_iff`,
    `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_lt_trueDetectionProb`,
    `Papers.arxiv_2601_00350.ex3_subjectiveDetectionProb_ne_trueDetectionProb`.

---

### 4. Section 3.3, Example 5 (`lines 709–727`)

- **Source location (`arXiv:2601.00350v1`)**: Section 3.3, Example 5
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, lines 709–727).
- **Note**: Section 2 (line 221) defines a cumulative effort schedule $E$ as nonnegative and
  nondecreasing on $[0, \infty)$ with $E(t) > 0$ for all $t > 0$, which allows $E(0) > 0$ (as in
  Figure 3 on line 858). Under Example 5's hypothesis $E(t) > \ln 4$ for all $t > 0$, if
  $0 < E(0) \le \ln 4$, the piecewise plan $\varphi$ assigns $\varphi(2, 0) = E(0)/2$ at $t = 0$ and
  $\varphi(2, t) = \frac{1}{2}(E(t) - \ln 4)$ for $t > 0$. On the continuous affine schedule
  $E(t) = \ln 4 + t$, $\varphi(2, 0) = \frac{1}{2}\ln 4 > \frac{1}{4}\ln 4 = \varphi(2, \frac{1}{2}\ln 4)$,
  so $t \mapsto \varphi(2, t)$ fails to be nondecreasing across $t = 0$ and $\varphi \notin \Phi(E)$.
  Under $E(t) > \ln 4$ for all $t > 0$, membership $\varphi \in \Phi(E)$ holds if and only if
  $E(0) = 0$, $E(0) > \ln 4$, or $E(t) \ge E(0) + \ln 4$ for all $t > 0$ (while all detection
  probability inequalities for $t > 0$ hold without any restriction at $t = 0$).
- **Lean counterexample & amended statements** (`Papers/arxiv_2601_00350/Suboptimality.lean`):
  - Counterexample on $E(t) = \ln 4 + t$:
    `Papers.arxiv_2601_00350.ex5AltPlan_not_inPlanClass_linear`.
  - Sharp characterization and boundary sufficiency theorems:
    `Papers.arxiv_2601_00350.ex5AltPlan_inPlanClass_iff`,
    `Papers.arxiv_2601_00350.ex5AltPlan_inPlanClass`.

---

### 5. Section 4, Example 7 (`lines 820–852`)

- **Source location (`arXiv:2601.00350v1`)**: Section 4, Example 7
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, lines 820–852).
- **Note**: For $d(x, y) = 1 - e^{-cy}$ ($c > 0$) on $X = \{1, 2\}$, inverting
  $q_x(y) = c\pi(x)e^{-cy} = \lambda$ introduces a $1/c$ scale factor in $q_x^{-1}(\lambda)$:
  1. Both cells are active under $\pi$, $\pi_1$, and $\pi_2$ when
     $E(t) > \frac{1}{c}\max\{\ln\frac{p}{1-p}, \ln\frac{p_1}{1-p_1}, \ln\frac{1-p_2}{p_2}\}$
     (note $\frac{1-p_2}{p_2} > 1$ since $p_2 < 1/2$), rather than the unscaled maximum on line 820.
     At $c = 0.3$, $p_1 = 0.99$, $p_2 = 0.17$, $w = 0.75$ (where $p = wp_1 + (1-w)p_2 = 0.785$
     rather than $0.75$ on line 849), the switching threshold is $\frac{1}{0.3}\ln 99 \approx 15.317$;
     under the schedule $E(t) = \ln 99 + t$ from Figure 3 (line 858) at $t = 1$
     ($E(1) = \ln 99 + 1 \approx 5.595$), one actually has
     $P^{\#}[\varphi^\star_c(\cdot, 1)] < P^{\#}[\varphi^\star(\cdot, 1)]$, opposite to line 851.
  2. Above the $\frac{1}{c}$-scaled threshold, $\varphi^\star(1, t) = \frac{1}{2}(E(t) + \frac{1}{c}\ln\frac{p}{1-p})$,
     so the factor $c$ cancels in $-c\varphi^\star(1, t)$: the odds exponents in lines 828 and 844
     are $1/2$, $w/2$, and $(1-w)/2$ (not $c/2$, $cw/2$, and $c(1-w)/2$), and line 839 has a minor
     typographical slip $\ln(p_1/(1-p_2))$ for $\ln(p_1/(1-p_1))$. Above $E(t) > \frac{1}{0.3}\ln 99$,
     the numerical comparison $(1/99)^{3/8}(83/17)^{1/8} < (43/157)^{1/2}$ holds and confirms
     $P^{\#}[\varphi^\star(\cdot, t)] < P^{\#}[\varphi^\star_c(\cdot, t)]$ for all $t > 0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2601_00350/Mixtures.lean`):
  - Counterexample at $c = 3/10$, $p_1 = 99/100$, $p_2 = 17/100$, $w = 3/4$, $E(t) = \ln 99 + t$,
    $t = 1$: `Papers.arxiv_2601_00350.ex7_unscaled_threshold_counterexample`.
  - Repaired $\frac{1}{c}$-scaled formulas and dominance theorems:
    `Papers.arxiv_2601_00350.ex7_trueDetectionProb_eq`,
    `Papers.arxiv_2601_00350.ex7_paperParams_trueDetectionProb_lt`,
    `Papers.arxiv_2601_00350.ex7_paperParams_concrete_trueDetectionProb_lt`.

---

### 6. Section 4, Example 8 (`lines 879–905`)

- **Source location (`arXiv:2601.00350v1`)**: Section 4, Example 8
  (`TrueVsSubjective_optimalsearch_Arvix_v1.tex`, lines 879–905).
- **Note**: Convolving independent normal random variables adds variances, whereas forming a
  composite prior density $\pi_{\mathrm{mix}} = w\pi_1 + (1 - w)\pi_2$ takes a convex linear
  combination of densities. Whenever $\sigma_1 \ne \sigma_2$ and $w \in (0, 1)$, $\pi_{\mathrm{mix}}$
  is not equal to the single bivariate normal density $\pi_\sigma$ with pooled variance
  $\sigma^2 = w\sigma_1^2 + (1 - w)\sigma_2^2$ (for instance $\pi_{\mathrm{mix}}(0, 0) > \pi_\sigma(0, 0)$).
  At the paper's parameters $\sigma_1 = 2$, $\sigma_2 = 1/2$, $w = 1/2$, and $E(t) = t$:
  - Because $\pi_{\mathrm{mix}}(0, 0) = \frac{17}{16\pi}$ is sharply peaked near the origin, the
    uniformly optimal plan $\varphi^\star_{\mathrm{mix}}$ for the actual mixture density
    $\pi_{\mathrm{mix}}$ satisfies
    $P^{\#}[\varphi^\star_c(\cdot, t_0)] < P^{\#}[\varphi^\star_{\mathrm{mix}}(\cdot, t_0)]$ at
    small positive times $t_0 > 0$, reversing to
    $P^{\#}[\varphi^\star_{\mathrm{mix}}(\cdot, t)] < P^{\#}[\varphi^\star_c(\cdot, t)]$ for large
    budgets $E(t) > \frac{16\pi}{9}(\ln 17)^2$.
  - Meanwhile, if $\varphi^\star$ is the uniformly optimal plan for the variance-pooled bivariate
    normal density $\pi_\sigma$ ($\sigma^2 = w\sigma_1^2 + (1 - w)\sigma_2^2$), then
    $P^{\#}[\varphi^\star(\cdot, t)] < P^{\#}[\varphi^\star_c(\cdot, t)]$ holds for all $t > 0$.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2601_00350/Mixtures.lean`):
  - Non-Gaussianity and small-budget reversal for the true mixture:
    `Papers.arxiv_2601_00350.ex8MixtureDensity_ne_planarGaussian`,
    `Papers.arxiv_2601_00350.ex8_mixture_early_reversal`.
  - Large-budget dominance for the true mixture and all-time dominance against the variance-pooled
    Gaussian:
    `Papers.arxiv_2601_00350.ex8_mixture_large_budget_lt`,
    `Papers.arxiv_2601_00350.ex8_variancePooled_trueDetectionProb_lt`,
    `Papers.arxiv_2601_00350.ex8_paperParams_variancePooled_trueDetectionProb_lt`.

---

### 7. Section 5 (`lines 932–944`) and Section 6 (`lines 954–981`)

- **Source location (`arXiv:2601.00350v1`)**: Section 5 (Equation (12), lines 932–944)
  and Section 6, Theorem 6.1 & Remark 3 (lines 954–981).
- **Discrepancies**:
  1. **Section 5 continuous Lebesgue case (lines 932–944)**: In the discrete case under counting
     measure, $\psi(x, t) = E(t)\mathbf{1}_{\{x = x_0\}}(x)$ belongs to $\Phi(E)$ and is the unique
     plan maximizing $P^{\#}[\varphi(\cdot, t)]$ at every $t \ge 0$. In the continuous Euclidean
     case ($\mathbb{R}^n$, $n \ge 1$, Lebesgue measure), however, $\{x_0\}$ has measure zero so
     $\int_X \psi(x, t)\,dx = 0 < E(t)$ for $t > 0$ ($\psi \notin \Phi(E)$), and by concentrating
     effort $E(t)$ onto shrinking balls around an interior point $x_0 \in \mathrm{int}(X)$, no plan
     $\psi^\star \in \Phi(E)$ attains $\sup_{\varphi \in \Phi(E)} P^{\#}[\varphi(\cdot, t)]$ when
     $d(x_0, \cdot)$ is strictly increasing on $[0, \infty)$.
  2. **Section 6, Theorem 6.1 support hypothesis (lines 954–966)**: For a continuous target
     distribution on $\mathbb{R}^1$ with continuous density
     $\pi(x) = \frac{3}{2}x^2 \mathbf{1}_{[-1, 1]}(x)$, the origin $x_0 = 0$ belongs to the support
     of the distribution (both topological support $\overline{\{\pi \ne 0\}} = [-1, 1]$ and measure
     support $\mathrm{supp}(\Pi) = [-1, 1]$), yet $\pi(0) = 0$ gives $q_0(y) \equiv 0$,
     $\varphi^\star(0, t) = 0$, and $P^{\#}[\varphi^\star(\cdot, t)] = 0 \not\to 1$. Strengthening
     $x_0 \in \mathrm{supp}(\Pi)$ to $\pi(x_0) > 0$ (which is the condition invoked in the proof on
     line 963, and coincides with $x_0 \in \mathrm{supp}(\Pi)$ in the discrete case of Remark 1)
     makes $\lim_{t \to \infty} P^{\#}[\varphi^\star(\cdot, t)] = 1$ hold unconditionally.
  3. **Section 6, Remark 3 example formula (lines 969–981)**: In the polar-coordinate formula on
     lines 970–978, $t \mapsto e^{-t}$ on $0 < r \le R(t)$ is strictly decreasing in $t$ (violating
     search-plan monotonicity $t \mapsto \varphi(x, t)$), $r = 0$ at $x_0 = (0, 0)$ falls into the
     `"otherwise"` branch, and $Wvt - I(t) = Wvt - \pi R^2(t)e^{-t} < 0$ for small $t > 0$ because
     $R^2(t) \propto \sqrt{t}$. Replacing it with the expanding-annulus plan
     $\varphi(x, t) = \mathbf{1}_{\{1 < \|x\|^2 \le 1 + E(t)/\pi\}}(x)$ on $\mathbb{R}^2$ gives a
     monotone, budget-exact plan in $\Phi(E)$ with $P^{\#}[\varphi(\cdot, t)] = 0$ for all $t \ge 0$.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2601_00350/TrueOptimalityAndAsymptotics.lean`):
  - Section 5 discrete uniqueness, location-oblivious impossibility, and continuous non-attainment:
    `Papers.arxiv_2601_00350.sec5_isUniformlyTrueOptimalPlan_discrete_iff`,
    `Papers.arxiv_2601_00350.sec5_not_exists_common_trueOptimalPlan_discrete`,
    `Papers.arxiv_2601_00350.sec5_not_inPlanClass_pointMassPlan_continuous`,
    `Papers.arxiv_2601_00350.sec5_not_exists_trueOptimalPlan_continuous`.
  - Section 6 Theorem 6.1 vanishing-density support counterexample and $\pi(x_0) > 0$ convergence:
    `Papers.arxiv_2601_00350.thm61_not_tendsto_vanishingOriginDensity`,
    `Papers.arxiv_2601_00350.tendsto_trueDetectionProb_waterFillingPlan_atTop`,
    `Papers.arxiv_2601_00350.tendsto_trueDetectionProb_continuous_atTop`,
    `Papers.arxiv_2601_00350.rem61_tendsto_trueDetectionProb_discrete_atTop`.
  - Section 6 Remark 3 formula checks and repaired expanding-annulus search plan:
    `Papers.arxiv_2601_00350.rem63_not_isSearchPlanOn_of_exp_neg`,
    `Papers.arxiv_2601_00350.rem63_exists_written_annulus_budget_neg`,
    `Papers.arxiv_2601_00350.rem63_inPlanClass_expandingAnnulusPlan`,
    `Papers.arxiv_2601_00350.rem63_kinematic_expandingAnnulusPlan`.

---

### 8. Continuous measurability hypotheses and canonical vs. arbitrary uniformly optimal plans

- **Source locations (`arXiv:2601.00350v1`)**:
  - Section 2, Theorems 2.1(ii) and 2.2 (`lines 169, 243, 250–275`).
  - Section 3.1.1, Theorem 3.1 (`lines 289–292`) and Section 3.1.2, Theorem 3.2 (`lines 436–439`).
  - Section 6, Theorem 6.1 and Remark 1 (`lines 954–968`).
- **Note**:
  1. **Benign measurability and dimension hypotheses**: In the continuous Lebesgue setting on
     `EuclideanSpace ℝ (Fin n)`, `exists_uniformlyOptimalPlan_continuous` (`Defs.lean`) explicitly
     records ambient dimension positivity `0 < n` (stated in Section 2, line 169),
     possibility-region measurability `MeasurableSet s`, and `AEStronglyMeasurable (fun x ↦ d x y)
     (volume.restrict s)`. Likewise, `isUniformlyOptimalPlan_waterFillingPlan_continuous`
     (`Defs.lean`) and `tendsto_trueDetectionProb_continuous_atTop`
     (`TrueOptimalityAndAsymptotics.lean`) assume product measurability
     `AEStronglyMeasurable (fun x ↦ d x y * π x) (volume.restrict s)` needed for Lebesgue
     integration.
  2. **Canonical `waterFillingPlan` vs. arbitrary `IsUniformlyOptimalPlan`**:
     - *Discrete case*: Under counting measure `Measure.count`, every uniformly optimal search plan
       is uniquely determined on the possibility area (`eq_waterFillingPlan_of_isUniformlyOptimalPlan_count`
       in `Defs.lean`). Consequently, Theorem 3.1
       (`subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform`,
       `subjectiveMeanTime_eq_trueMeanTime_discrete_uniform` in `DiscreteEquality.lean`) and the
       discrete asymptotic remark (`rem61_tendsto_trueDetectionProb_discrete_atTop` in
       `TrueOptimalityAndAsymptotics.lean`) hold for **every** `IsUniformlyOptimalPlan`.
     - *Continuous case*: In positive dimension `0 < n`, modifying Stone's `waterFillingPlan` to
       `0` on the Lebesgue-null singleton `{x₀}` preserves `IsUniformlyOptimalPlan`
       (`isUniformlyOptimalPlan_zero_at_singleton_continuous` in `Defs.lean`) while forcing
       $P^{\#}[\varphi^\star(\cdot, t)] = 0$ for all $t \ge 0$, refuting pointwise equality at $x_0$
       in Theorem 3.2 (`exists_isUniformlyOptimalPlan_continuous_uniform_ne_trueDetectionProb` in
       `ContinuousEquality.lean`) and pointwise convergence to $1$ at $x_0$ in Theorem 6.1
       (`thm61_exists_isUniformlyOptimalPlan_not_tendsto` in `TrueOptimalityAndAsymptotics.lean`).
       Pointwise results holding for every $x_0 \in X$ therefore use Stone's canonical
       `waterFillingPlan` from Theorem 2.2 (matching the paper's proofs on lines 485–506 and line
       961), while for an **arbitrary** `IsUniformlyOptimalPlan` both results hold
       `volume.restrict s`-almost everywhere
       (`subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform_ae` and
       `thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan`).

## Source & Attribution

- **Title**: *The true detection probability versus the subjective detection probability of a uniformly optimal search plan*
- **Author**: Liang Hong (Department of Mathematical Sciences, The University of Texas at Dallas)
- **Copyright**: Copyright © 2026 Liang Hong, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2601.00350 (`arXiv:2601.00350v1`, posted `2026-01-01`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed "as-is" and without warranties or representations of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2601_00350/*.lean`) and companion documentation (`README.md`) are an AI-generated adaptation of `arXiv:2601.00350v1` that translates and formalizes the paper's mathematical definitions, theorems, examples, remarks, and statement repairs in Lean 4. No endorsement by or affiliation with the original author is implied.

---

## Scope & Foundations

This directory provides a complete, unconditional formalization of `arXiv:2601.00350v1` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Zero external axioms or open conjectures**: Every theorem, proposition, example, and mathematical remark across Sections 2–6 of `arXiv:2601.00350v1` — together with the underlying Koopman–Stone water-filling optimality theory and Arkin–Stone discrete and continuous Euclidean existence theorems cited in Section 2 — is proved from first principles on `Mathlib` measure spaces (`Measure.count` on countable discrete spaces and `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin n)`).
- **Reusable search-theory infrastructure**: Measure-theoretic stationary search carriers, Koopman–de Guenin regular detection concavity, Koopman–Stone inverse marginal return water-filling (`marginalReturn`, `invMarginalReturn`, `totalInvMarginal`, `invTotalMarginal`, `waterFillingPlan`), and Arkin–Stone discrete and Euclidean existence theorems live in `PaperLib/Optimization/OptimalSearch/`.
- **Statement discrepancies**: Seven statement and calculation discrepancies in `arXiv:2601.00350v1` are formalized with both explicit counterexamples under the paper's standing assumptions and sharp amended statements; see `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section (`arXiv:2601.00350v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Reusable foundations (Section 2 prerequisites) | `PaperLib/Optimization/OptimalSearch/{Basic,WaterFilling,Asymptotics,DiscreteExistence,Existence}.lean` | `IsTargetDensityOn`, `IsAllocationOn`, `effortCost`, `IsRegularDetectionOn`, `subjectiveDetectionProb`, `InPlanClass`, `IsUniformlyOptimalPlan`, `waterFillingPlan`, `isUniformlyOptimalPlan_waterFillingPlan`, `exists_uniformlyOptimalPlan_count`, `exists_uniformlyOptimalPlan_euclidean` |
| **Section 2**: Notation, setup, existence & water-filling (Theorems 2.1 and 2.2) | `Papers/arxiv_2601_00350/Defs.lean` | `trueDetectionProb`, `subjectiveMeanTime`, `trueMeanTime`, `exists_uniformlyOptimalPlan_discrete`, `exists_uniformlyOptimalPlan_continuous`, `isUniformlyOptimalPlan_waterFillingPlan_discrete`, `isUniformlyOptimalPlan_waterFillingPlan_continuous`, `eq_waterFillingPlan_of_isUniformlyOptimalPlan_count`, `isUniformlyOptimalPlan_zero_at_singleton_continuous`, two-cell exponential and planar radial/Gaussian closed forms |
| **Section 3.1.1**: Discrete equality $P[\varphi^\star(\cdot, t)] = P^{\#}[\varphi^\star(\cdot, t)]$ (Theorem 3.1, Remark, Example 1) | `Papers/arxiv_2601_00350/DiscreteEquality.lean` | `subjectiveDetectionProb_eq_trueDetectionProb_discrete_uniform`, `subjectiveMeanTime_eq_trueMeanTime_discrete_uniform`, non-homogeneous discrete remark (`rem31_*`), `ex1_*` |
| **Section 3.1.2**: Continuous equality $P[\varphi^\star(\cdot, t)] = P^{\#}[\varphi^\star(\cdot, t)]$ (Theorem 3.2, Remark, Example 2) | `Papers/arxiv_2601_00350/ContinuousEquality.lean` | `subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform`, `subjectiveMeanTime_eq_trueMeanTime_continuous_uniform`, `subjectiveDetectionProb_eq_trueDetectionProb_continuous_uniform_ae`, `exists_isUniformlyOptimalPlan_continuous_uniform_ne_trueDetectionProb`, non-homogeneous continuous remark (`rem32_*`), `ex2_*` |
| **Section 3.2**: Strict separation $P[\varphi^\star(\cdot, t)] \ne P^{\#}[\varphi^\star(\cdot, t)]$ for all $t > 0$ (Examples 3 & 4) | `Papers/arxiv_2601_00350/Separation.lean` | `ex3_waterFillingPlan`, `ex3_subjectiveDetectionProb_lt_trueDetectionProb`, `ex3_subjectiveDetectionProb_ne_trueDetectionProb`, `ex4_waterFillingPlan`, `ex4_subjectiveDetectionProb_ne_trueDetectionProb` |
| **Section 3.3**: Suboptimality of $\varphi^\star$ in $P^{\#}$ (Examples 5 & 6) | `Papers/arxiv_2601_00350/Suboptimality.lean` | `ex5AltPlan`, `ex5AltPlan_inPlanClass_iff`, `ex5AltPlan_not_inPlanClass_linear`, `ex5_subjectiveDetectionProb_lt`, `ex5_trueDetectionProb_lt`, `ex5_trueMeanTime_lt`, `ex6AltPlan`, `ex6AltPlan_inPlanClass`, `ex6_subjectiveDetectionProb_lt`, `ex6_trueDetectionProb_lt`, `ex6_trueMeanTime_lt` |
| **Section 4**: Inconsistent target distributions & composite plans (Examples 7 & 8) | `Papers/arxiv_2601_00350/Mixtures.lean` | `ex7CompositePlan`, `ex7_unscaled_threshold_counterexample`, `ex7_trueDetectionProb_eq`, `ex7_paperParams_trueDetectionProb_lt`, `ex8MixtureDensity`, `ex8CompositePlan`, `ex8MixtureDensity_ne_planarGaussian`, `ex8_mixture_early_reversal`, `ex8_mixture_large_budget_lt`, `ex8_variancePooled_trueDetectionProb_lt` |
| **Section 5**: Unsolvability of uniform true-detection maximization (Equation (12)) | `Papers/arxiv_2601_00350/TrueOptimalityAndAsymptotics.lean` | `IsUniformlyTrueOptimalPlan`, `pointMassPlan`, `sec5_isUniformlyTrueOptimalPlan_discrete_iff`, `sec5_not_exists_common_trueOptimalPlan_discrete`, `sec5_not_inPlanClass_pointMassPlan_continuous`, `sec5_not_exists_trueOptimalPlan_continuous` |
| **Section 6**: Asymptotic convergence $\lim_{t \to \infty} P^{\#}[\varphi^\star(\cdot, t)] = 1$ (Theorem 6.1 & Remarks 1–3) | `Papers/arxiv_2601_00350/TrueOptimalityAndAsymptotics.lean` | `tendsto_trueDetectionProb_waterFillingPlan_atTop`, `tendsto_trueDetectionProb_continuous_atTop`, `thm61_tendsto_trueDetectionProb_ae_of_isUniformlyOptimalPlan`, `thm61_exists_isUniformlyOptimalPlan_not_tendsto`, `rem61_tendsto_trueDetectionProb_discrete_atTop`, `thm61_not_tendsto_vanishingOriginDensity`, `rem62_not_tendsto_scaledExpSensor_prob_one`, `rem63_kinematic_expandingAnnulusPlan` |

---

## Verification

Build and verify the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2601_00350.Defs Papers.arxiv_2601_00350.DiscreteEquality Papers.arxiv_2601_00350.ContinuousEquality Papers.arxiv_2601_00350.Separation Papers.arxiv_2601_00350.Suboptimality Papers.arxiv_2601_00350.Mixtures Papers.arxiv_2601_00350.TrueOptimalityAndAsymptotics
lake exe axioms --module Papers.arxiv_2601_00350.TrueOptimalityAndAsymptotics
```
