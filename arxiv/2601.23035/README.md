# Formalization of `arXiv:2601.23035` (`TRIGA`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization* (`arXiv:2601.23035v1`, `2026-01-30`), compiled cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Exact source inspected: `AHN_12-01-2026.tex` (`arXiv:2601.23035v1`, dated `2026-01-30`).

---

### Statement Discrepancy 1: Implicit asymptotic threshold (`k₀ ≥ N`, `1 - δ √(s ε_k) > 0`, `1 - s ε_k > 0`) in fixed-`k₀` Theorem `\ref{theorem:grad-algo}`

- **Location in `AHN_12-01-2026.tex` (`arXiv:2601.23035v1`)**:
  - Definition `\eqref{def:energy-function-grad-algo}` (lines 399–408), Lemma `\ref{lemma:convergence_rate_grad_algo}` (lines 412–455), and Theorem `\ref{theorem:grad-algo}` (lines 482–495), together with its proof step at lines 532–535.
- **Note**:
  - The statement of Theorem `\ref{theorem:grad-algo}` assumes only the parameter system `\eqref{condition:tikhonov-sequence}` starting at $k_0$, and states the one-step Lyapunov inequality `\eqref{theorem:grad-algo_main_inequa}` and integrated energy bound
    $$E_{k+1} \le \frac{\gamma_{k_0}}{\gamma_{k+1}} E_{k_0} + \frac{1}{2\gamma_{k+1}} \left( \sum_{j=k_0}^k \gamma_j \theta_j \right) \|x^*\|^2$$
    for all $k \ge k_0$.
  - Inside the proof (lines 532–535), the authors pass to a threshold index $N$ ("without loss of generality, assume that $k_0 \ge N$") at which $1 - s\varepsilon_k > 0$ and $1 - \delta\sqrt{s\varepsilon_k} > 0$, because $1 - \delta\sqrt{s\varepsilon_k}$ appears in the denominators of $\alpha_k$, $\mu_{k+1}$, and $\theta_k$ and multiplies $\beta_k = q(1 - \delta\sqrt{s\varepsilon_k})$. In addition, $E_{k_0}$ references $\varepsilon_{k_0-1}$, requiring $k_0 \ge 2$ when $\varepsilon$ is positive from $k \ge 1$.
  - At a fixed $k = k_0 = 2$, conditions $(\mathcal{K}_0)$ alone permit $1 - \delta\sqrt{s\varepsilon_2} < 0$ (even though $\varepsilon_k \to 0$ ensures positivity for all sufficiently large $k$), making $\alpha_2 < 0$, $\beta_2 < 0$, and $1 + \mu_2 < 0$, which reverses the signs at $k = 2$ in Theorem `\ref{theorem:grad-algo}` and in the specialized energy bounds of Lemma `\ref{lemma:convergence_rate_grad_algo}`.
- **Formalized counterexample**:
  - `Papers.arxiv_2601_23035.errata_theorem_grad_algo_fixed_k0_false` in [`LyapunovErratum.lean`](Papers/arxiv_2601_23035/LyapunovErratum.lean) constructs $(H, f) = (\mathbb{R}, x \mapsto x^2 / 2)$ ($L = 1$, $x^* = 0$), parameters $s = 1/20$, $\delta = 6/5$, $q = 1$, $a = 2$, $b = 100$, $\lambda = 11/10$, $k_0 = 2$, $x_0 = 0$, $x_1 = 1$, and the nonincreasing vanishing schedule `errataSchedule` ($\varepsilon_0 = 20$, $\varepsilon_1 = 19$, $\varepsilon_2 = 10201/720$, $\varepsilon_k = \frac{125}{144}(1000/(k+997))^2$ for $k \ge 3$).
  - All standing assumptions (`ConvexOn`, `HasLipschitzGrad 1`, `IsTikhonovSchedule`, `IsTrigaSeq`, `TrigaK0` at $k_0 = 2$) hold, yet $\gamma_3 / \gamma_2 < 0$, $E_3 \ge 0 > (\gamma_2 / \gamma_3) E_2$, and all three specialized inequalities of Lemma `\ref{lemma:convergence_rate_grad_algo}` fail at $k = 2$.
- **Repair formalized**:
  - [`Lyapunov.lean`](Papers/arxiv_2601_23035/Lyapunov.lean) formalizes both the fixed-`k₀` theorem with explicit positivity hypotheses (`triga_lyapunov_step`, `triga_lyapunov_bound`, `triga_lyapunov_bound_of_pred_lt`) and the unconditional asymptotic theorem (`exists_triga_lyapunov_bound`) yielding $N \ge \max(k_0, 2)$ directly from `IsTikhonovSchedule` and `TrigaK0`.

---

### Statement Discrepancy 2: Lower bound on `b` in Printed Row 5 of Table `\ref{table:condition_necessary_parameters}`

- **Location in `AHN_12-01-2026.tex` (`arXiv:2601.23035v1`)**:
  - Table `\ref{table:condition_necessary_parameters}` (line 861, Row 5, with footnote definitions at line 865), following the quadratic analysis `\eqref{condition:K1_ii}` (lines 807–849).
- **Note**:
  - For $\delta \ge 2$, $q \in ]0, 1]$, and $a \in ]1/q, +\infty[$, Row 5 prints $b \in ]\widehat{b}, +\infty[$ together with $\lambda \in ]\widehat{\lambda}, \delta[$, where
    $$\widehat{b} = \frac{(a \delta)^2}{\delta^2 a(aq - 1) + (1 + a(1-q))^2}, \qquad \widehat{\lambda} = \max\left\{\frac{1 + q}{2 + q}\delta, \frac{b}{2(b-1)}\left(\delta + \sqrt{\delta^2 + \frac{4(1-b)}{b}}\right)\right\}.$$
  - While $b > \widehat{b}$ characterizes $\lambda_+ < \frac{a}{1 + a(1-q)} \delta$ when $a \le 1/q$ (Row 4), for $a > 1/q$ one has $\frac{a}{1 + a(1-q)} > 1$, so $b > \widehat{b}$ alone does not ensure $\widehat{\lambda} < \delta$. Whenever $\widehat{b} < b \le \delta^2$, one has $\lambda_+ \ge \delta$ and hence $\widehat{\lambda} \ge \delta$, leaving the printed interval $]\widehat{\lambda}, \delta[$ empty.
- **Formalized counterexample**:
  - `Papers.arxiv_2601_23035.errata_printedTableRow5_empty` in [`ParameterTable.lean`](Papers/arxiv_2601_23035/ParameterTable.lean) shows that at $\delta = 3$, $q = 1$, $a = 2$, $b = 2$ (where $\widehat{b} = 36/19 < 2$), `PrintedTableRow5 3 1 2 2 lam` is uninhabited for every `lam : ℝ` (since $\widehat{\lambda} = 3 + \sqrt{7} > 3$, and no `s, L, lam` satisfy `TrigaK1 3 s L 2 2 1 lam`).
- **Repair formalized**:
  - Replacing the lower bound $b > \widehat{b}$ by $b > \delta^2$ (`RepairedTableRow5` in [`ParameterTable.lean`](Papers/arxiv_2601_23035/ParameterTable.lean), matching Row 6) restores both soundness (`trigaK1_of_repairedTableRow5`) and nonemptiness (`exists_repairedTableRow5`) for all $\delta \ge 2$ and $0 < q \le 1$.

---

### Statement Discrepancy 3: Unstated step-size condition `L * s < 1` in Theorem `\ref{theorem:conv_rate_grad_algo}` (and Theorem `\ref{theorem:conv_rate_grad_algo_k^2}`)

- **Location in `AHN_12-01-2026.tex` (`arXiv:2601.23035v1`)**:
  - Theorem `\ref{theorem:conv_rate_grad_algo}` (lines 879–888) and Theorem `\ref{theorem:conv_rate_grad_algo_k^2}` (lines 1072–1081).
- **Note**:
  - Standing assumption `\eqref{assumption}` (lines 317–323), line 331 ($s := h^2 > 0$), and Algorithm `\ref{algo:triga}` (lines 346–361) impose no upper bound on the step-size $s$. Theorem `\ref{theorem:conv_rate_grad_algo}` states convergence rates for $\varepsilon_k = 1/k^p$ ($0 < p < 2$) assuming only convexity of $f$ and $L$-Lipschitz continuity of $\nabla f$, without mentioning `\eqref{condition:constant-parameter}` or the step-size bound $0 < s < 1/L$ (noted earlier in Remark `\ref{remark:choices_parameter}`, lines 868–872, via $L s < q / (q + 1) < 1$; in Subsection 3.2, `\eqref{condition:constant-parameter}` is fixed in the preceding prose at line 1048 but omitted from the statement of Theorem `\ref{theorem:conv_rate_grad_algo_k^2}`).
  - Without $L s < 1$, explicit gradient steps with $s \ge 2/L$ on $f(x) = x^2/2$ ($L = 1$) oscillate and stay bounded away from $0$ for every $\delta > 0$ and $0 < p < 2$.
- **Formalized counterexample**:
  - `Papers.arxiv_2601_23035.errata_theorem_conv_rate_grad_algo_stepSize_false` in [`PolynomialRate.lean`](Papers/arxiv_2601_23035/PolynomialRate.lean) takes $(H, f) = (\mathbb{R}, x \mapsto x^2 / 2)$ ($L = 1$), $p = 1$ ($\varepsilon_k = 1/k$), $s = 2$ ($L s = 2 \ge 1$), $\delta = 1/2$, $x_0 = 0$, $x_1 = 1$, proves by induction that $(-1)^{k+1} x_k \ge 1$ and $\|x_{k+1} - x_k\| \ge 2$ for all $k \ge 1$, and refutes the $O(1/k)$ value rate, $O(1/k^{1/2})$ viscosity tracking rate, strong convergence $x_k \to 0$, and $O(1/k^{3/4})$ velocity rate.
- **Repair formalized**:
  - [`PolynomialRate.lean`](Papers/arxiv_2601_23035/PolynomialRate.lean) (`triga_polynomial_convergence_rate`) includes the explicit hypothesis `hLs : L * s < 1` (along with `hs : 0 < s` and `hδ : 0 < δ`).
  - [`CriticalRate.lean`](Papers/arxiv_2601_23035/CriticalRate.lean) (`triga_critical_convergence_rate`) includes the Subsection 3.2 hypothesis `hK1 : TrigaK1 δ s L a b q lam` (which entails $L s < q / (q + 1) < 1$), proved satisfiable for every $L s < 1$ by `exists_critical_rate_params_of_mul_lt_one`.

## Source & Attribution

- **Title**: *Accelerated Inertial Gradient Algorithms with Vanishing Tikhonov Regularization*
- **Author(s)**: Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen
- **Copyright**: Copyright © 2026 Samir Adly, Vinh Thanh Ho, Huu Nhan Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.23035 (`arXiv:2601.23035`, exact formalized version: `arXiv:2601.23035v1`, `2026-01-30`); `AHN_12-01-2026.tex`, arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All formalization declarations live inside `namespace Papers.arxiv_2601_23035` and are re-exported by [`Papers/arxiv_2601_23035.lean`](Papers/arxiv_2601_23035/):

| Module | Contents |
|:--- |:--- |
| [`AnalyticTools.lean`](Papers/arxiv_2601_23035/AnalyticTools.lean) | Appendix sum–integral inequality, Stolz–Cesàro limit wrapper, Big-O criteria, extended descent lemma |
| [`ViscosityCurve.lean`](Papers/arxiv_2601_23035/ViscosityCurve.lean) | Standing setup, `minimizerSet`, `minNormMinimizer`, `IsTikhonovSchedule`, `tikhonovObj`/`tikhonovGrad`, `viscosityPoint`, weak-compactness strong convergence, and difference bounds |
| [`Parameters.lean`](Papers/arxiv_2601_23035/Parameters.lean) | Decay system $(\mathcal{K}_0)$ (`TrigaK0`), constant-parameter system $(\mathcal{K}_1)$ (`TrigaK1`), necessity `trigaK1_of_trigaK0`, five-case quadratic analysis |
| [`ParameterTable.lean`](Papers/arxiv_2601_23035/ParameterTable.lean) | Table 1 predicates (`TableRow1`–`TableRow6`, `PrintedTableRow5`, `RepairedTableRow5`), Row 5 counterexample and repair, step-size witnesses |
| [`Algorithm.lean`](Papers/arxiv_2601_23035/Algorithm.lean) | `TRIGA` recurrence (`trigaPair`, `trigaIter`, `trigaAuxIter`), `IsTrigaSeq`, phase-space identities, Lyapunov parameters & energy, suboptimality/tracking/velocity bounds |
| [`LyapunovEstimates.lean`](Papers/arxiv_2601_23035/LyapunovEstimates.lean) | Algebraic cancellation identities and one-step weighted energy bounds for kinetic, mixed, and potential energy |
| [`Lyapunov.lean`](Papers/arxiv_2601_23035/Lyapunov.lean) | Coefficient nonpositivity, one-step discrete Lyapunov inequality (`triga_lyapunov_step`), and integrated energy bounds (`triga_lyapunov_bound`, `exists_triga_lyapunov_bound`) |
| [`LyapunovErratum.lean`](Papers/arxiv_2601_23035/LyapunovErratum.lean) | Fixed-`k₀` counterexample `errata_theorem_grad_algo_fixed_k0_false` on `ℝ` |
| [`CriticalSchedule.lean`](Papers/arxiv_2601_23035/CriticalSchedule.lean) | Schedule admissibility, `TrigaK0` verification, and polynomial `trigaGamma` lower bound for $\varepsilon_k = c / k^2$ |
| [`CriticalRate.lean`](Papers/arxiv_2601_23035/CriticalRate.lean) | Stolz–Cesàro energy decay, $O(1/k^2)$ value rate and $O(1/k)$ velocity rate (`triga_critical_convergence_rate`), parameter witness |
| [`PolynomialSchedule.lean`](Papers/arxiv_2601_23035/PolynomialSchedule.lean) | Schedule admissibility, `TrigaK0` verification, and stretched-exponential `trigaGamma` lower bound for $\varepsilon_k = 1 / k^p$ ($0 < p < 2$) |
| [`PolynomialRate.lean`](Papers/arxiv_2601_23035/PolynomialRate.lean) | $O(1/k^p)$ value rate, viscosity tracking, strong convergence $x_k \to x^*$, $O(1/k^{(2+p)/4})$ velocity rate (`triga_polynomial_convergence_rate`), parameter monotonicity remark, and step-size counterexample (`L * s ≥ 1`) |
| [`Examples.lean`](Papers/arxiv_2601_23035/Examples.lean) | Joint intended-domain non-vacuity on arbitrary real Hilbert spaces and Section 4 Problem 1 on `EuclideanSpace ℝ (Fin (2 * n))` |

## Upstream Canonical Carriers & Theorem Reuse

- `TauCeti.HasLipschitzGrad`, `TauCeti.hasLipschitzGrad_half_norm_sq`, `apply_le_add_inner_add_div_norm_sq`, `StrongConvexOn.add_inner_add_half_le_of_hasFDerivAt`, `StrongConvexOn.half_mul_norm_sub_sq_le_of_isMin`, `ConvexOn.add_inner_le_of_hasFDerivAt` (`PaperLib.Analysis.Optimization.Smoothness`).
- `Optimization.existsUnique_isMinOn_of_strongConvexOn_closed` (`PaperLib.Optimization.ProjectedFlow.ParametricEnvelope`).
- `Filter.tendsto_stolz_cesaro_atTop` (`PaperLib.Analysis.SpecificLimits.StolzCesaro`).
- `InnerProductSpace.isCompact_toWeakSpace_closedBall` (`PaperLib.Analysis.Convex.AdjointRangeRepresenter`), `TauCeti.isSeqCompact_toWeakSpace_of_isCompact` (`TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact`), and `TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto` (`TauCeti.Topology.Algebra.Module.WeakSpace`).
- `AntitoneOn.integral_le_sum_Ico`, `AntitoneOn.sum_le_integral_Ico` (`Mathlib.Analysis.SumIntegralComparisons`).
- `Asymptotics.IsBigO` (`=O[Filter.atTop]`) and `EuclideanSpace ℝ (Fin (2 * n))`.

## Source-to-Lean Correspondence

| Paper Item (`AHN_12-01-2026.tex`, `arXiv:2601.23035v1`) | Lean Declaration(s) |
|:--- |:--- |
| Assumption `\eqref{assumption}`, minimum-norm solution $x^*$ | `minimizerSet`, `existsUnique_minNormMinimizer`, `minNormMinimizer` |
| Tikhonov schedule (`ε_k`) & objective `\eqref{def:function_varphi_k}` | `IsTikhonovSchedule`, `tikhonovObj`, `tikhonovGrad`, `viscosityPoint` |
| Lemma `\ref{lemma:visco-curve}` | `norm_viscosityPoint_le_norm_minNormMinimizer`, `tendsto_viscosityPoint_minNormMinimizer` |
| Lemma `\ref{lemma:difference-tikhonov-value}` | `tikhonovObj_viscosityPoint_sub_le`, `norm_viscosityPoint_sub_sq_le`, `norm_viscosityPoint_sub_le` |
| Algorithm `\eqref{algo:triga}` & `\eqref{phase-space}` | `trigaPair`, `trigaIter`, `trigaAuxIter`, `IsTrigaSeq`, `IsTrigaSeq.phase_diff` |
| Energy `\eqref{def:energy-function-grad-algo}` & Lemma `\ref{lemma:convergence_rate_grad_algo}` | `trigaEnergy`, `trigaStdEnergy`, `trigaEnergy_suboptimality_le`, `trigaEnergy_viscosity_dist_sq_le`, `trigaEnergy_velocity_sq_le`, `tendsto_minNormMinimizer_of_tendsto_trigaEnergy_div` |
| Condition `\eqref{condition:tikhonov-sequence}` $(\mathcal{K}_0)$ | `TrigaK0` |
| Theorem `\ref{theorem:grad-algo}` & `\eqref{theorem:grad-algo_main_inequa}` | `triga_lyapunov_step`, `triga_lyapunov_bound`, `exists_triga_lyapunov_bound` (Note 1: `errata_theorem_grad_algo_fixed_k0_false`) |
| Proposition `\ref{proposition:constant-parameter}` $(\mathcal{K}_1)$ & `\eqref{condition:K1_ii}` | `TrigaK1`, `trigaK1_of_trigaK0`, `lambdaMinus`, `lambdaPlus`, `lambdaZero`, `quad_cond_iii_iff_of_*` |
| Table `\ref{table:condition_necessary_parameters}` & Remark `\ref{remark:choices_parameter}` | `TableRow1`–`TableRow6`, `PrintedTableRow5`, `RepairedTableRow5`, `errata_printedTableRow5_empty`, `trigaK1_of_*`, `exists_*`, `exists_trigaK1_of_mul_lt_{div,one}` |
| Theorem `\ref{theorem:conv_rate_grad_algo}` ($1/k^p$, $0<p<2$) & `\eqref{upper-bound-gamma}` | `isTikhonovSchedule_one_div_rpow`, `trigaK0_one_div_rpow_of_trigaK1`, `trigaGamma_one_div_rpow_lower_bound`, `triga_polynomial_energy_isBigO`, `triga_polynomial_convergence_rate` (Note 3: `errata_theorem_conv_rate_grad_algo_stepSize_false`) |
| Remark `\ref{remark:particular_case_plessthan2}`(v) | `strictAntiOn_succ_rpow_half_div`, `remark_particular_case_delta_le` |
| Theorem `\ref{theorem:conv_rate_grad_algo_k^2}` ($c/k^2$) | `isTikhonovSchedule_div_sq`, `exists_trigaK0_div_sq`, `trigaGamma_div_sq_lower_bound`, `triga_critical_energy_isBigO`, `triga_critical_convergence_rate`, `exists_critical_rate_params_of_mul_lt_one` |
| Section 4.1 (, Problem 1) | `simpleQuadObj`, `simpleQuadGrad`, `simpleQuadMin`, `simpleQuad_polynomial_rate`, `simpleQuad_critical_rate` |
| Appendix , `\ref{theorem:stolz-cesaro}`, `\ref{lemma:big-o}`, `\ref{lemma:descent-lemma}`, `\ref{lemma:extended-descent-lemma}` | `sum_le_intervalIntegral_le_sum_of_continuousOn_antitoneOn`, `AntitoneOn.integral_le_sum_Ico`, `tendsto_div_stolz_cesaro_eventually`, `IsBigOAtTop`, `isBigO_atTop_of_tendsto_norm_div`, `TauCeti.HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq`, `extended_descent_lemma` |

## Scope Note on Section 4 Numerical Experiments

Section 4 presents MATLAB R2024b empirical performance profiles on three test problems (simple quadratic, SuiteSparse/synthetic linear least-squares, and LIBSVM logistic regression). The mathematical model of Problem 1 (the non-strongly-convex quadratic $f$ on $\mathbb{R}^{2n}$, its $2$-Lipschitz gradient, minimum-norm minimizer $x^* = (1/2, \ldots, 1/2)$, and full instantiation of the polynomial and critical convergence theorems) is formalized in [`Examples.lean`](Papers/arxiv_2601_23035/Examples.lean); the empirical runtime and iteration benchmarks on MATLAB datasets are outside the mathematical theorem scope.
