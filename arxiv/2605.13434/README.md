# Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System Heterogeneity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2605.13434v1` (`arxiv_asgd.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms. Every sound mathematical result in the paper—including Theorems 4.1, 4.3, and B.9, Corollaries 4.2 and 4.4, Lemmas B.1–B.8, Appendix C heterogeneity necessity/separation, Appendix F analytical examples, and the sound parts of Appendix D.2—is formally proved, while the inaccurate Appendix D.2 constant-delay identity (Eq. (21), `arxiv_asgd.tex:1643-1654`) is formally refuted with sharp amended statements and its strictly dependent rate derivation (`arxiv_asgd.tex:1656-1667`) omitted (see `## Formalization Notes`).

## Formalization Notes

Documented discrepancies between compiled claims in `arxiv_asgd.tex` (`arXiv:2605.13434v1`) and Lean 4 verification under standard Lean axioms (`Papers.arxiv_2605_13434`).

### 1. Appendix D.2 (Eq. (21), `arxiv_asgd.tex:1643-1654`): Non-Constant Steady-State Delays and Exact $\Gamma_i$ Formula

#### Claimed Statement in `arXiv:2605.13434v1`

In Appendix D.2 (Delay-Adaptive ASGD, lines 1643–1654), when analyzing Delay-Adaptive ASGD under harmonic computation times (Assumption 3.1), the paper asserts that in steady state every update of worker $i$ experiences a constant per-worker gradient delay

$$\delta_i = \frac{\tau_i n}{\tau_H} - 1$$

(Eq. (21)), and uses this constant-delay equality to conclude that worker $i$'s aggregate stepsize, cycle stepsize, and sum of squared stepsizes over a cycle of length $K = \tau_{\max} n / \tau_H$ equal

$$\Gamma_i = \frac{\gamma \tau_{\max} \tau_H}{n \tau_i^2}, \qquad \alpha = \gamma \frac{\tau_{\max} \tau_H}{n} \sum_{i=1}^n \tau_i^{-2}, \qquad A = \gamma^2 \frac{\tau_{\max} \tau_H^2}{n^2} \sum_{i=1}^n \tau_i^{-3},$$

before substituting these expressions into the Theorem B.9 / Corollary 4.2 template (`arxiv_asgd.tex:1656-1667`) to derive a leading wall-clock complexity term $\frac{\hat\Delta \hat{L} \sigma^2}{n \varepsilon^2} \tau_{\mathrm{DA}}$ with $\tau_{\mathrm{DA}} \coloneqq n \frac{\sum_{i=1}^n \tau_i^{-3}}{(\sum_{i=1}^n \tau_i^{-2})^2}$.

#### Why the Claim Fails

Under heterogeneous harmonic computation times (including ascending-index tie-breaking `canonicalSchedule`), the cycle-periodic execution schedule generally does not space all occurrences of a fast worker uniformly:

1. **Per-worker delays vary within a cycle**: Even when $\tau = (1, 2)$ (the simplest two-worker harmonic periods with $\tau_1 \neq \tau_2$), any valid cyclic schedule of length $K = 3$ executes worker $0$ twice and worker $1$ once. The first execution of worker $0$ after worker $1$ sees a delay of $1$ step (one update by worker $1$ intervened), whereas the second execution of worker $0$ immediately follows worker $0$'s own previous step and sees a delay of $0$. Thus no constant $\delta_0$ exists, even though the claimed formula gives $\delta_0 = 1 \cdot 2 / (4/3) - 1 = 1/2$ (not even an integer).
2. **Strict inequalities for $\Gamma_i$, $\alpha$, and $A$**: By Cauchy–Schwarz on $\sum_{k : i_k = i} (1 + \delta_k)^{-1}$ subject to $\sum_{k : i_k = i} (1 + \delta_k) = K$, equality $\Gamma_i = \gamma \tau_{\max} \tau_H / (n \tau_i^2)$ holds if and only if $1 + \delta_k$ is constant across all cycle slots $k$ assigned to worker $i$. Whenever delays vary across slots of worker $i$, $\Gamma_i$ is strictly larger than the claimed right-hand side for all $\gamma > 0$, and consequently both $\alpha = \sum_i \Gamma_i$ and $A = \sum_k (\gamma / (1 + \delta_k))^2$ exceed the claimed closed forms whenever $\gamma \neq 0$.

Note that the main theorems of the paper (Theorems 4.1, 4.3, and B.9, Corollaries 4.2 and 4.4, and Lemmas B.1–B.8), Appendix C, Appendix F, the Delay-Adaptive ASGD objective-inconsistency characterization in Appendix D.2 (`delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent` in `NonVacuity.lean`), and the algebraic properties of $\tau_{\mathrm{DA}}$ (`delayAdaptiveMeanTime_eq_of_const`, `harmonicMeanTime_le_delayAdaptiveMeanTime`, `delayAdaptiveMeanTime_le_mul_minTime`, and the numerical skew inequalities) remain completely independent of Eq. (21) and are formally proved. Downstream results not formalized (strictly dependent on Eq. (21)): the unlabelled Delay-Adaptive ASGD cycle and wall-clock time complexity derivation in Appendix D.2 (`arxiv_asgd.tex:1656-1667`), which substitutes the constant-delay $\alpha$ and $A$ formulas (`arxiv_asgd.tex:1651-1654`) into the Theorem B.9 / Corollary 4.2 template to claim the leading term $(\hat\Delta \hat{L} \sigma^2 / (n \varepsilon^2)) \tau_{\mathrm{DA}}$.

#### Formal Counterexamples in `Papers/arxiv_2605_13434/HeterogeneityAndBaselines.lean`

All standing assumptions (`IsHarmonicPeriods`, `IsCyclicSchedule`, $\gamma \neq 0$) hold jointly and are inhabited on `![1, 2]` (`isHarmonicPeriods_one_two`, `isCyclicSchedule_canonicalSchedule ![1, 2]`) and `![1, 100]` (`isHarmonicPeriods_one_hundred`, `isCyclicSchedule_canonicalSchedule ![1, 100]`), as well as by the joint 2D stochastic witness in `NonVacuity.lean`:

- `Papers.arxiv_2605_13434.one_two_nonconstant_steadyDelay`: for $\tau = (1, 2)$ (`isHarmonicPeriods_one_two`) and *any* valid cyclic schedule `sched` (specialized to `canonicalSchedule ![1, 2]` in `Papers.arxiv_2605_13434.delayAdaptiveGamma_canonical_one_two_zero`), worker `0` attains both `steadyDelay = 1` and `steadyDelay = 0`, giving a counterexample to `∃ δ : ℕ, ∀ k, sched k = 0 → steadyDelay ... sched k = δ`.
- `Papers.arxiv_2605_13434.delayAdaptiveGamma_one_two_zero` (and `Papers.arxiv_2605_13434.delayAdaptiveGamma_canonical_one_two_zero`): for $\tau = (1, 2)$ and any valid cyclic schedule,
  $$\Gamma_0 = \frac{3\gamma}{2} \neq \frac{4\gamma}{3} = \frac{\gamma \tau_{\max} \tau_H}{n \tau_0^2} \qquad (\gamma \neq 0).$$
- `Papers.arxiv_2605_13434.delayAdaptiveAlpha_one_two`, `Papers.arxiv_2605_13434.delayAdaptiveSqSum_one_two`, and `Papers.arxiv_2605_13434.delayAdaptive_alpha_sq_canonical_one_two`: for $\tau = (1, 2)$ and any valid cyclic schedule (including `canonicalSchedule ![1, 2]`),
  $$\alpha = \frac{11\gamma}{6} \neq \frac{5\gamma}{3} = \gamma \frac{\tau_{\max} \tau_H}{n} \sum_{i=1}^n \tau_i^{-2}, \qquad A = \frac{49\gamma^2}{36} \neq \gamma^2 = \gamma^2 \frac{\tau_{\max} \tau_H^2}{n^2} \sum_{i=1}^n \tau_i^{-3} \qquad (\gamma \neq 0).$$
- `Papers.arxiv_2605_13434.steadyDelay_one_hundred_counts` and `Papers.arxiv_2605_13434.delayAdaptiveGamma_one_hundred_zero` (specialized in `Papers.arxiv_2605_13434.delayAdaptiveGamma_canonical_one_hundred_zero`): for $\tau = (1, 100)$ (`isHarmonicPeriods_one_hundred`, matching Appendix F.2's parameter pair), $99$ slots of worker `0` have `steadyDelay = 0` and $1$ slot has `steadyDelay = 1`, yielding
  $$\Gamma_0 = \frac{199\gamma}{2} \neq \frac{10000\gamma}{101} = \frac{\gamma \tau_{\max} \tau_H}{n \tau_0^2} \qquad (\gamma \neq 0).$$

#### Sharp Amended Statements in `Papers/arxiv_2605_13434/HeterogeneityAndBaselines.lean`

- **Exact slot-delay partition identity** (`Papers.arxiv_2605_13434.sum_one_add_steadyDelay_eq_cycleLen`): for every `IsHarmonicPeriods τ`, every `IsCyclicSchedule τ sched`, and every worker $i$,
  $$\sum_{k : \text{sched}(k) = i} (1 + \delta_k) = K = \text{cycleLen}(\tau).$$
- **Cycle-average delay equality** (`Papers.arxiv_2605_13434.avg_steadyDelay_eq`): the claimed quantity $\tau_i n / \tau_H - 1$ equals the **average** steady-state delay of worker $i$ over a cycle,
  $$\frac{1}{K_i} \sum_{k : \text{sched}(k) = i} \delta_k = \frac{\tau_i n}{\tau_H} - 1.$$
- **Sharp aggregate stepsize lower bound** (`Papers.arxiv_2605_13434.delayAdaptiveGamma_ge`): for all $\gamma \ge 0$, every valid cyclic schedule, and every worker $i$, Cauchy–Schwarz gives
  $$\frac{\gamma \tau_{\max} \tau_H}{n \tau_i^2} \le \Gamma_i,$$
  with equality under homogeneous computation times (`Papers.arxiv_2605_13434.uniformTimes_coincidence`).

## Source & Attribution

- **Title**: *Rescaled Asynchronous SGD: Optimal Distributed Optimization under Data and System Heterogeneity*
- **Author(s)**: Ammar Mahran, Artavazd Maranjyan, Peter Richtárik
- **Copyright**: Copyright © 2026 Ammar Mahran, Artavazd Maranjyan, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13434 (`arXiv:2605.13434v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all sound mathematical definitions, assumptions, algorithms, lemmas, theorems, corollaries, analytical examples, and heterogeneity/baseline comparisons in the compiled source `arxiv_asgd.tex` (`arXiv:2605.13434v1`) under standard Lean axioms:

- **Problem setup & algorithms**: smoothness assumptions, unbiased stochastic gradients, bounded variance, bounded heterogeneity (`BoundedHeterogeneity` and `BoundedGradDiff`), harmonic computation times (`IsHarmonicPeriods`), canonical cyclic update schedules (`canonicalSchedule`, `IsCyclicSchedule`), Asynchronous SGD (`asgdState`), and its cyclic reformulation (`cyclicState_eq_asgdState`).
- **Convergence theory**: Lemmas B.1–B.8 (`cycleNoise_integral_norm_sq_le`, `integral_norm_cycleBias_sq_le`, `integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le`, `integral_norm_stochGrad_sq_le`, `cycleGradSqSum_le_div`, `sum_integral_norm_cycleBias_sq_le_div`, `cycleStep_decomposition`, `near_stationarity_abstract_bias_of_hasLipschitzGrad`), Theorems 4.1, 4.3, and B.9 (`rasgd_convergence_bound`, `vasgd_convergence_bound`, `weighted_convergence_bound`), and wall-clock time complexities in Corollaries 4.2 and 4.4 (`rasgd_time_complexity`, `vasgd_time_complexity`).
- **Baselines, heterogeneity necessity, and 1D examples**: Appendix C single-cycle counterexample (`heterogeneity_necessity_counterexample`) and quadratic separation (`quadratic_separation_one_three`), Appendix D.2 Delay-Adaptive ASGD mean-time bounds (`harmonicMeanTime_le_delayAdaptiveMeanTime`, `delayAdaptiveMeanTime_le_mul_minTime`), skew examples, and Eq. (21) refutations/repairs, Appendix F analytical 1D minimizers (`exTenOne_*`, `exTenTwo_*`), and Section 4 / Appendix D.2 objective-inconsistency characterizations under linear independence plus a concrete 2D joint stochastic non-vacuity witness (`witness_convergence_hypotheses_satisfied`, `witness_time_complexity_hypotheses_satisfied`).
- **Non-theorem empirical & informal content**: Experimental training runs and plots (in Section 5, Appendix E, and Appendix F) and the informal literature discussion of Concurrent ASGD (Appendix D.1, `arxiv_asgd.tex:1609-1619`) contain no formal theorems of the paper and are outside the scope of the Lean 4 proof artifact.

## Module Map

| Module | Contents & Main Declarations (`Papers.arxiv_2605_13434`) | Source Correspondence (`arxiv_asgd.tex`) |
| --- | --- | --- |
| [`Papers.arxiv_2605_13434`](Papers/arxiv_2605_13434/) | Root re-export of all 7 paper modules | Full paper |
| [`Defs`](Papers/arxiv_2605_13434/Defs.lean) | Smoothness, assumptions (`UnbiasedStochGrad`, `BoundedGradVariance`, `BoundedHeterogeneity`), harmonic periods, `canonicalSchedule`, `asgdState`, `cyclicState_eq_asgdState`, `rescaledStepsize`, `vanillaStepsize`, cycle terms | Sections 1–4 (Algorithms 1–2) |
| [`Stochastic`](Papers/arxiv_2605_13434/Stochastic.lean) | `stepFiltration`, `cycleFiltration`, `indep_comap_stepFiltration`, $L^2$ propagation, martingale difference noise, Lemma B.1 (`cycleNoise_integral_norm_sq_le`), Lemma B.4 (`integral_norm_stochGrad_sq_le`) | Appendix B (Lemmas B.1, B.4) |
| [`BiasBounds`](Papers/arxiv_2605_13434/BiasBounds.lean) | Lemma B.2 (`integral_norm_cycleBias_sq_le`), Lemma B.3 (`integral_norm_cyclicWorkerModel_sub_cycleIterate_sq_le`), Lemma B.5 (`cycleGradSqSum_le_div`), Lemma B.6 (`sum_integral_norm_cycleBias_sq_le_div`) | Appendix B (Lemmas B.2, B.3, B.5, B.6) |
| [`DescentLemma`](Papers/arxiv_2605_13434/DescentLemma.lean) | Lemma B.7 (`cycleStep_decomposition`), Lemma B.8 (`near_stationarity_abstract_bias`, `near_stationarity_abstract_bias_of_hasLipschitzGrad`) | Appendix B (Lemmas B.7, B.8) |
| [`Convergence`](Papers/arxiv_2605_13434/Convergence.lean) | Theorem B.9 (`weighted_convergence_bound`), Theorem 4.1 (`rasgd_convergence_bound`), Corollary 4.2 (`rasgd_time_complexity`), Theorem 4.3 (`vasgd_convergence_bound`), Corollary 4.4 (`vasgd_time_complexity`) | Section 4 & Appendix B (Theorems 4.1, 4.3, B.9; Corollaries 4.2, 4.4) |
| [`HeterogeneityAndBaselines`](Papers/arxiv_2605_13434/HeterogeneityAndBaselines.lean) | Appendix C counterexample (`heterogeneity_necessity_counterexample`) & `quadratic_separation_one_three`; Appendix D.2 `τ_DA` bounds, formalization notes counterexamples & adjusted formulations; Appendix F 1D minimizers | Appendices C, D.2, F |
| [`NonVacuity`](Papers/arxiv_2605_13434/NonVacuity.lean) | Homogeneous coincidence (`uniformTimes_coincidence`), linear-independence necessity (`freqWeightedObj_eq_uniformObj_iff_of_linearIndependent`, `delayAdaptiveObj_eq_uniformObj_iff_of_linearIndependent`), 2D joint stochastic witness (`witness_convergence_hypotheses_satisfied`, `witness_time_complexity_hypotheses_satisfied`) | Section 4, Appendix D.2 & Theorems 4.1, 4.3, B.9 / Corollaries 4.2, 4.4 |
