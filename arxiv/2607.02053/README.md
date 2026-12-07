# Lower Bounds for Anytime Acceleration of Gradient Descent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Lower Bounds for Anytime Acceleration of Gradient Descent"* (`arXiv:2607.02053`) by Chung-En Tsai, Ilyas Fatkhullin, Liang Zhang, and Niao He.

## Formalization Notes

The main impossibility theorems (`thm:function_value_impossibility` and `thm:gradient_norm_impossibility`) and all supporting polynomial and asymmetric Huber bounds of `arXiv:2607.02053` hold in full generality. Below we record two minor quantifier adjustments in intermediate/discussion statements (each paired with a counterexample satisfying all standing assumptions and a sharp amended theorem) together with two minor typographical notes in the manuscript.

### 1. Schedule-Dependence of the Constant in Lemma 2.3 (`lem:bound_on_large_step_to_bound_on_sum`)

- **Source location**: `quadratic.tex`, lines 221–228, `arXiv:2607.02053`.
- **Statement in manuscript**: For any $\boldsymbol{\eta} \in (0, \infty)^{\mathbb{N}}$ with $Q_n(\boldsymbol{\eta}) = O(1)$,
  $$\eta_{1:n} \le c \cdot \left(n\sqrt{M_n} + M_n \log n + n\right), \quad \forall n \in \mathbb{N},$$
  *"for some universal constant $c > 0$"*.
- **Clarification**: By the manuscript's notation (`introduction.tex`, line 164), $Q_n(\boldsymbol{\eta}) = O(1)$ means $\limsup_{n\to\infty} Q_n(\boldsymbol{\eta}) < \infty$, i.e., $Q_n(\boldsymbol{\eta}) \le B$ for all $n \in \mathbb{N}$ for some schedule-dependent constant $B > 0$. In the proof (`quadratic.tex`, lines 264–271), integrating Lemma 2.2 introduces $(M_n - 9)\log Q_n(\boldsymbol{\eta})$, which is absorbed on line 271 into $\eta_{1:n} = O(n\sqrt{M_n} + M_n\log n + n)$ with an implicit constant depending on $B$ (hence on $\boldsymbol{\eta}$). No single $\boldsymbol{\eta}$-independent constant $c > 0$ can satisfy the inequality simultaneously for all $n \in \mathbb{N}$ (or even all $n \ge 2$) across all positive schedules with $Q_n(\boldsymbol{\eta}) = O(1)$: given any $c > 0$, choosing $N \ge 2$ with $c \log N < N / 2$ and setting $\eta_k = (4c + 4)^2$ for $1 \le k \le N$ and $\eta_k = 1$ for $k > N$ yields a positive schedule with $Q_m(\boldsymbol{\eta}) = O(1)$ while $\eta_{1:N} = N M_N > c(N\sqrt{M_N} + M_N\log N + N)$.
- **Counterexample and amended theorems (`Papers/arxiv_2607_02053/Quadratic.lean`)**:
  - Counterexamples to an $\boldsymbol{\eta}$-independent constant for all $n \ge 2$ and all $n \ge 1$: `Papers.arxiv_2607_02053.not_exists_universal_const_stepSum_le_two_le` and `Papers.arxiv_2607_02053.not_exists_universal_const_stepSum_le`.
  - Sharp amended statements: `Papers.arxiv_2607_02053.exists_const_stepSum_le_of_quadRate_isBigO` and `Papers.arxiv_2607_02053.stepSum_isBigO_of_quadRate_isBigO` establish the bound for all $n \ge 1$ with a schedule-dependent constant $c > 0$ (matching line 271 and all downstream uses in Sections 4 and 5.1); `Papers.arxiv_2607_02053.stepSum_eventually_le_universal_of_quadRate_isBigO` additionally proves that the universal constant $c = 48$ holds eventually as $n \to \infty$; and `Papers.arxiv_2607_02053.stepSum_le_explicit` gives the exact non-asymptotic bound retaining $\log Q_n(\boldsymbol{\eta})$.

### 2. Threshold Range $t \ge 1$ in Section 5.2 (`sec:tightness_of_number_bound`)

- **Source location**: `discussion.tex`, lines 48–59, `arXiv:2607.02053`.
- **Statement in manuscript**: For a positive stepsize schedule $\boldsymbol{\eta}$ whose first $n$ entries form the Chebyshev set $\{\gamma_{n,k} : k \in [n]\}$, line 58 states
  $$N_n(t) \ge \frac{2n+1}{\pi\sqrt{t}} - 1, \quad \forall t > 0.$$
- **Clarification**: Line 52 rewrites $\sin\bigl(\frac{n-k+1}{2n+1}\pi\bigr) < \frac{1}{\sqrt{t}}$ using $\arcsin\bigl(\frac{1}{\sqrt{t}}\bigr)$ and line 56 applies $\arcsin x \ge x$ for $x \in [0, 1]$, which requires $\frac{1}{\sqrt{t}} \le 1$, i.e., $t \ge 1$. Since $\gamma_{n,k} > 1$ for every $k \in [n]$, when $0 < t < 1$ the left-hand side saturates at $N_n(t) = n$ while $\frac{2n+1}{\pi\sqrt{t}} - 1 \to \infty$ as $t \to 0^+$ (for instance, at $n = 1$ and $t = 1/100$, $N_1(1/100) = 1 < \frac{30}{\pi} - 1$). Note that Lemma 2.2 itself concerns $t > 8$, where $t \ge 1$ holds automatically.
- **Counterexample and amended theorems (`Papers/arxiv_2607_02053/Discussion.lean`)**:
  - Counterexample for $0 < t < 1$: `Papers.arxiv_2607_02053.not_forall_pos_largeStepCount_ge_chebyshevStep`.
  - Sharp amended statements: `Papers.arxiv_2607_02053.largeStepCount_ge_of_image_eq_chebyshevStep` proves $N_n(t) \ge \frac{2n+1}{\pi\sqrt{t}} - 1$ for all $t \ge 1$, and `Papers.arxiv_2607_02053.largeStepCount_eq_self_of_image_eq_chebyshevStep_of_le_one` proves $N_n(t) = n$ for all $t \le 1$.

### Minor Typographical Notes (Handled Silently in Formalization)

- **`helper_lemmas.tex`, line 41**: The displayed inequality writes $b - a$ in the denominator on $[\mu, L]$, whereas its proof on line 54 writes and proves the intended $L - \mu$ (`Papers.arxiv_2607_02053.polyInfNorm_derivative_le`).
- **`discussion.tex`, lines 85–92**: In the displayed alternating Chebyshev tuple, the labels *"for odd $n$"* and *"for even $n$"* are transposed relative to the verbal construction on line 83 (placing $\gamma_{n,n}$ in the middle and alternating left and right yields $(1, 3, \dots, n-1, n, n-2, \dots, 2)$ for even $n$ and $(2, 4, \dots, n-1, n, n-2, \dots, 1)$ for odd $n$), and line 85 writes $\boldsymbol{\eta}^{(n)} \in (0, \infty)^{\mathbb{N}}$ whereas line 92 sets tail entries past $n$ to $0$. Both the positive-tail schedule (`altChebyshevSchedule`) and zero-tail schedule (`altChebyshevScheduleZeroTail`) are formalized and proved to satisfy $Q_n(\boldsymbol{\eta}^{(n)}) = (2n+1)^{-2} = O(n^{-2})$.

## Source & Attribution

- **Title**: *Lower Bounds for Anytime Acceleration of Gradient Descent*
- **Author(s)**: Chung-En Tsai, Ilyas Fatkhullin, Liang Zhang, Niao He
- **Copyright**: Copyright © 2026 Chung-En Tsai, Ilyas Fatkhullin, Liang Zhang, Niao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02053 (`arXiv:2607.02053v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, and analytical constructions in Sections 1–5 and Appendix B of `arXiv:2607.02053` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_02053`, with zero `sorry`s and zero external axiomatized pillars:

- **Main anytime lower bounds (`MainResults.lean`)**:
  - `not_fnRate_isLittleO_rpow_neg_four_div_three` (and univariate strengthening `not_fnRateDim_one_isLittleO_rpow_neg_four_div_three`): no positive non-adaptive stepsize schedule $\boldsymbol{\eta} \in (0, \infty)^{\mathbb{N}}$ achieves $R_n(\boldsymbol{\eta}) = o(n^{-4/3})$ for worst-case function-value suboptimality over $1$-smooth convex functions on $\mathbb{R}^d$.
  - `not_gradRate_isLittleO_inv` (and univariate strengthening `not_gradRateDim_one_isLittleO_inv`): no positive non-adaptive stepsize schedule $\boldsymbol{\eta} \in (0, \infty)^{\mathbb{N}}$ achieves $G_n(\boldsymbol{\eta}) = o(n^{-1})$ for worst-case squared gradient norm suboptimality over $1$-smooth convex functions on $\mathbb{R}^d$.
- **Quadratic polynomial reduction and large-stepsize counting bounds (`Defs.lean`, `Quadratic.lean`, `HelperLemmas.lean`)**:
  - Genuine Euclidean function class $\mathscr{F}_1(\mathbb{R}^d)$ on `EuclideanSpace ℝ (Fin d)` with unconditional nonemptiness and boundedness proofs (`bddAbove_fnRateSet`, `bddAbove_gradRateSet`) ensuring `sSup`-defined worst-case rates $R_n(\boldsymbol{\eta})$ and $G_n(\boldsymbol{\eta})$ are finite for every schedule and horizon.
  - Chebyshev extremal polynomial bounds (`minNormPoly`, `sInf_polyInfNorm_eq`, `condRatio_deriv_bound_le_polyInfNorm`), shifted Markov brothers' inequality (`polyInfNorm_derivative_le`), and layer-cake representation (`integral_eq_layer_cake`).
  - Quadratic stepsize-sum lower bound $Q_n(\boldsymbol{\eta}) \ge \frac{1}{4(1 + 2\eta_{1:n})}$, unbounded stepsizes $\limsup_{n\to\infty} \eta_n = \infty$ under $Q_n(\boldsymbol{\eta}) = o(n^{-1})$, tail-count upper bound $N_n(t) \le \log Q_n(\boldsymbol{\eta}) + 2\log(6n) + \frac{8n}{\sqrt{t}-2}$ for $t > 8$, and prefix-sum bound $\eta_{1:n} = O(n\sqrt{M_n} + M_n \log n + n)$ under $Q_n(\boldsymbol{\eta}) = O(1)$.
- **Asymmetric Huber overshooting analysis (`AsymmetricHuber.lean`)**:
  - Smoothness, convexity, and unique minimizer of the asymmetric Huber family `asymHuber`, exact trajectory tracking through an arbitrary large step $\eta_m > 1$, and non-permutation-invariant lower bounds on $R_n(\boldsymbol{\eta})$ and $G_n(\boldsymbol{\eta})$.
- **Necessary conditions and Chebyshev tightness (`Discussion.lean`)**:
  - Necessary scaling $\eta_n = \Theta_{\mathcal{N}}(n^{2/3})$ and $\eta_{1:n} = \Theta_{\mathcal{N}}(n^{4/3})$ along record-stepsize indices $\mathcal{N}$ whenever $R_n(\boldsymbol{\eta}) = O(n^{-4/3})$.
  - Chebyshev stepsize schedules achieving $Q_n(\boldsymbol{\eta}) = (2n+1)^{-2}$ and $N_n(t) \ge \frac{2n+1}{\pi\sqrt{t}} - 1$ for $t \ge 1$, together with the alternating Chebyshev permutation schedules of Section 5.3 (`altChebyshevSchedule`, `altChebyshevScheduleZeroTail`). Numerical plots in Figure 3 (Section 5.3) are empirical illustrations rather than formal theorems; their underlying permutation schedule and $O(n^{-2})$ quadratic rate are proved analytically.

See `## Formalization Notes` for two minor quantifier adjustments in intermediate/discussion bounds accompanied by counterexamples and sharp amended statements.

## Module Mapping

| Paper Section | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 1 & Section 2 (setup) | `Papers/arxiv_2607_02053/Defs.lean` | `IsPosSchedule`, `stepSum`, `stepMax`, `InFunctionClass`, `gdStepSeq`, `fnRate`, `gradRate`, `quadRate`, `stepMeasure`, `largeStepCount`, $Q_n \le R_n$, $Q_n \le G_n$ |
| Appendix B | `Papers/arxiv_2607_02053/HelperLemmas.lean` | `polyInfNorm`, `chebyshev_T_eval_piecewise`, `minNormPoly`, `sInf_polyInfNorm_eq`, `polyInfNorm_derivative_le`, `condRatio_deriv_bound_le_polyInfNorm`, `integral_eq_layer_cake` |
| Section 2.1–2.3 | `Papers/arxiv_2607_02053/Quadratic.lean` | `one_div_four_mul_stepSum_le_quadRate`, `limsup_ereal_eq_top_of_quadRate_isLittleO_inv`, `largeStepCount_le_log_quadRate`, `exists_const_stepSum_le_of_quadRate_isBigO` |
| Section 3 | `Papers/arxiv_2607_02053/AsymmetricHuber.lean` | `asymHuber`, `hasLipschitzGrad_asymHuber`, `asymHuber_le_fnRate`, `asymHuber_le_gradRate`, `step_le_one_add_mul_sqrt_fnRate`, `step_le_one_add_sqrt_mul_sqrt_gradRate` |
| Section 1.3 & Section 4 | `Papers/arxiv_2607_02053/MainResults.lean` | `recordStepSet`, `not_fnRate_isLittleO_rpow_neg_four_div_three`, `not_gradRate_isLittleO_inv`, univariate versions, `const_one_schedule_nonvacuity_witness` |
| Section 5.1–5.3 | `Papers/arxiv_2607_02053/Discussion.lean` | `necessary_conditions_of_fnRate_isBigO`, `chebyshevStep`, `quadRate_eq_of_image_eq_chebyshevStep`, `largeStepCount_ge_of_image_eq_chebyshevStep`, `altChebyshevSchedule` |
| Umbrella | `Papers/arxiv_2607_02053.lean` | Public re-export of all paper modules |
