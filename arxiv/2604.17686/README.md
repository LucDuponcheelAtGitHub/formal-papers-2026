# Steady-state Based Approach to Online Non-stochastic Control (`arXiv:2604.17686v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and main regret theorems in Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, and Cédric Langbort, *Steady-state Based Approach to Online Non-stochastic Control* (`arXiv:2604.17686v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the local mathematical adjustments and minor constant/domain discrepancies identified while formalizing Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, and Cédric Langbort, *Steady-state Based Approach to Online Non-stochastic Control* (`arXiv:2604.17686v1`, `root.tex`), together with the repaired Lean statements and compiling counterexample witnesses.

### 1. Omitted Batch Size Factor $H$ in Lemma 11 (Eq. (10))

- **Compiled location**: `root.tex`, Appendix B, Lemma 11, Eq. (10) (lines 545–558).
- **Note**: For iterates separated by $h > 0$ batches of length $H > 0$, the cumulative objective difference $\Delta(z) = \sum_{k=0}^{h-1} F_{n+k}(z)$ sums $h H$ stage costs of Lipschitz constant $L$, so $\Delta$ has Lipschitz constant $M = h H L$ rather than $h L$. Eq. (10) writes $50 \eta h L N^2 \bar D + 6 \frac{\epsilon}{h L H}$, omitting the factor $H$ in the first term (the factor $H$ is restored when Lemma 11 is substituted into the tracking bound in Appendix C, line 749).
- **Counterexample witnesses**: `Papers.arxiv_2604_17686.batchCost_lipschitz_requires_H_witness` in `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` proves that for $H \ge 2$, $L > 0$, and $L$-Lipschitz linear stage costs $f_t(x) = L x_0$ on $\mathbb{R}^1$, the single-batch objective $F_0(x) = \sum_{r < H} f_r(x)$ satisfies $|F_0(e_0) - F_0(0)| = H L > 1 \cdot L \cdot \|e_0 - 0\|_1$. Moreover, `Papers.arxiv_2604_17686.batched_ftpl_stability_requires_H_witness` gives a direct counterexample to the literal Eq. (10) inequality without $H$: on the 1D closed-loop steady-state set $\mathcal{Z} = \overline{B}(0, 1)$ ($A = 0$, $B = 1$, $\gamma = \kappa = 1$, $\bar D = 1$) with $1$-Lipschitz stage costs $f_t(x) = -x_0$, $H = 100$, $h = 1$, $\eta = 1/100$, $\varepsilon = 0$, and exact measurable FTPL minimizers, $\mathbb{E}[\|z^1(\sigma) - z^0(\sigma)\|_1] = 2(1 - e^{-1}) > 1 > 1/2 = 50 \eta h L N^2 \bar D + 6\varepsilon / (h L H)$.
- **Amended formalization**: `expected_batched_ftpl_stability_le` and `expected_batched_ftpl_stability_le_fifty` in `Papers/arxiv_2604_17686/FTPLStability.lean` include the explicit factor $H$ in the leading stability term:
  $$\mathbb{E}[\|z_{n+h}(\sigma) - z_n(\sigma)\|_1] \le 50 \eta h H L N^2 \bar D + \frac{6 \varepsilon}{h H L}.$$

### 2. Leading Constant in Theorem 8 and Term $(A)$ Perturbation Bound

- **Compiled location**: `root.tex`, Section IV, Theorem 8 (lines 378–389) and Appendix C, Term $(A)$ display (lines 625 and 637–639).
- **Note**: Under the uniform radius bound $\|z\|_\infty \le \bar D$ on $\mathcal{Z}$, the coordinatewise $\ell_\infty$ diameter of $\mathcal{Z}$ is $2 \bar D$ (`abs_sub_le_two_mul_of_mem_closedLoopSteadyStates` in `SteadyState.lean`), so $\mathbb{E}[\langle \sigma, z^\star - z^1 \rangle]$ is bounded by $2 \bar D N / \eta$ rather than $\bar D N / \eta$. Substituting the paper's learning rate $\eta = \left(5 L \sqrt{2 N T C}\right)^{-1}$ (with $C = 1 - \frac{\ln(2\kappa)}{\ln(1-\gamma)} + \frac{8\kappa^3}{\gamma^2}$) into $50 \eta N^2 T L^2 \bar D C + 2 \bar D N / \eta$ yields $(5 + 10) N L \bar D \sqrt{2 N T C} = 15 N L \bar D \sqrt{2 N T C}$ rather than $10 N L \bar D \sqrt{2 N T C}$ (while re-balancing with $\eta' = \left(5 L \sqrt{N T C}\right)^{-1}$ yields $20 N L \bar D \sqrt{N T C} = 10 \sqrt{2} N L \bar D \sqrt{2 N T C}$).
- **Counterexample witness**: `Papers.arxiv_2604_17686.integral_inner_sub_expVecMeasure_eq_two_mul_witness` in `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` proves that for $z_1 = (\bar D, \dots, \bar D)$ and $z_2 = (-\bar D, \dots, -\bar D)$ (both satisfying $|z_{k,i}| \le \bar D$), $\mathbb{E}_{\sigma \sim \mathrm{Exp}(\eta)^N}[\langle \sigma, z_1 - z_2 \rangle] = 2 \bar D N / \eta > \bar D N / \eta$ whenever $\bar D > 0$, $N \ge 1$, and $\eta > 0$.
- **Amended formalization**: `expected_batched_control_regret_le_sqrtT` in `Papers/arxiv_2604_17686/MainRegret.lean` proves the exact bound with leading coefficient $15$ under $\eta = \mathrm{batchLearningRate}(L, N, T, \gamma, \kappa)$, and `expected_batched_control_regret_le_rebalanced` proves the re-balanced bound with coefficient $20$ under $\eta' = \mathrm{rebalancedBatchLearningRate}(L, N, T, \gamma, \kappa)$.

### 3. Gradient-Growth Scaling in Assumption 5 vs. Appendix C and Theorem 8

- **Compiled location**: `root.tex`, Section II.B, Assumption 5 (lines 293–296), Section IV, Theorem 8 (lines 378–389), and Appendix C (lines 639 and 644–647).
- **Note**: Literal Assumption 5 states $\|\nabla f_t(x)\| \le L D$ for all $\|x\| \le D$. On the closed ball $\overline{B}(0, \bar D)$, this yields Lipschitz constant $L \bar D$ (`abs_sub_le_of_gradient_bound_closedBall` in `SteadyState.lean`) rather than $L$, whereas Appendix C (Eq. (12), line 646) and Theorem 8 treat each $f_t$ as $L$-Lipschitz on $\overline{B}(0, \bar D)$ (equivalently $\|\nabla f_t(x)\| \le L$ on $\|x\| \le \bar D$, or rescaling $L \mapsto L \bar D$).
- **Counterexample witness**: `Papers.arxiv_2604_17686.gradient_bound_lipschitz_requires_barD_witness` in `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` proves that for $L > 0$ and $\bar D > 2$, the quadratic cost $f(x) = \frac{1}{2} L x_0^2$ on $\mathbb{R}^1$ satisfies literal Assumption 5 ($\|\nabla f(x)\| \le L D$ for every $D \ge 0$ and $\|x\| \le D$), yet $|f(\bar D e_0) - f(0)| = \frac{1}{2} L \bar D^2 > L \bar D = L \|\bar D e_0 - 0\|$.
- **Formalization**: Both regimes are formalized in `Papers/arxiv_2604_17686/MainRegret.lean`: `expected_batched_control_regret_le_sqrtT` (and `expected_batched_control_regret_le_rebalanced`) formalizes Appendix C's $L$-Lipschitz regime with $L \bar D$ scaling, while `expected_batched_control_regret_le_sqrtT_of_gradient_bound` formalizes literal Assumption 5 at radius $\bar D$ with effective Lipschitz constant $L \bar D$, $\eta = (5 L \bar D \sqrt{2 N T C})^{-1}$, and $L \bar D^2$ scaling (requiring the non-degeneracy guard $0 < \bar D$ so $\eta$ is well-defined; when $\bar D = 0$, every trajectory state and steady state equals $0$ so regret is identically $0$).

### 4. Explicit $\gamma < 1$ Domain Guard in Definition 2, Lemma 7, and Theorem 8

- **Compiled location**: `root.tex`, Section II.A, Definition 2 (lines 242–256), Section III, Lemma 7 (lines 359–362), and Section IV, Theorem 8 (lines 378–389).
- **Note**: Definition 2 allows $\gamma \in (0, 1]$, whereas the canonical batch size $H = \lceil \frac{\ln(2\kappa)}{-\ln(1-\gamma)} \rceil$ in Lemma 7 and the complexity factor $C(\gamma, \kappa) = 1 - \frac{\ln(2\kappa)}{\ln(1-\gamma)} + \frac{8\kappa^3}{\gamma^2}$ in Theorem 8 divide by $\ln(1 - \gamma)$, which is undefined at $\gamma = 1$ (and totalizes to $\ln 0 = 0$ in Lean). (At the endpoint $\gamma = 1$, $\|J\| \le 0$ forces $A - B K = 0$, for which $H = 1$ already achieves zero transition error.)
- **Amended formalization**: `batchSizeOf_pos`, `batchSizeOf_le`, and `mul_one_sub_pow_batchSizeOf_le_half` in `BatchedControl.lean` and `regretComplexityFactor_pos`, `batchLearningRate_pos`, `rebalancedBatchLearningRate_pos`, `expected_batched_control_regret_le`, `expected_batched_control_regret_le_sqrtT`, `expected_batched_control_regret_le_sqrtT_of_gradient_bound`, and `expected_batched_control_regret_le_rebalanced` in `MainRegret.lean` include the explicit domain guard `γ < 1` alongside `0 < γ` (from `IsStronglyStabilizing`).

## Source & Attribution

- **Title**: *Steady-state Based Approach to Online Non-stochastic Control*
- **Author(s)**: Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, Cédric Langbort
- **Copyright**: Copyright © 2026 Vijeth Hebbar, Spencer Hutchinson, Mahnoosh Alizadeh, Cédric Langbort (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.17686 (`arXiv:2604.17686v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2604_17686/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Four minor constant, scaling, and domain adjustments relative to the source preprint are documented with exact repairs and compiling counterexample witnesses in `## Formalization Notes`. Experimental runtime and trajectory plots in Section V (Figure 1) are empirical simulation outputs and are outside theorem scope, while the concrete $3 \times 3$ / $3 \times 2$ LTI benchmark system, finite-bank approximate minimization reduction, and Appendix A disturbance superposition decomposition are formalized in `DisturbancesAndSimulations.lean`.

## Module Map

| Module | Source Correspondence | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_17686/SteadyState.lean` | Sections I–II & Appendix B (Eqs. (1)–(6), Assumption 1, Definitions 2–3, Assumptions 4–5, Remark 1, Lemma 10) | Discrete-time LTI rollouts, steady-state policy regret, $(\gamma, \kappa)$-strongly stabilizing gains $\mathcal{K}$, affine steady-state sets $\mathcal{X}(K)$ and $\mathcal{Z}$, $L^2$/$L^\infty$ bounds on $\mathcal{Z}$, and the gradient-bound-to-Lipschitz bridge on closed Euclidean balls. |
| `Papers/arxiv_2604_17686/FTPLBase.lean` | Section III & Appendix B (Algorithm 1, Definition 6, Theorem 9) | Coordinate $\ell_1$ norm, $\varepsilon$-approximate minimization predicate `IsApproxMinOn`, independent $\mathrm{Exp}(\eta)^N$ perturbation measure `expVecMeasure`, and pointwise/expected Be-the-Leader regret decompositions. |
| `Papers/arxiv_2604_17686/FTPLStability.lean` | Section IV & Appendices B–C (Lemma 11, Term $(A)$) | Generalized Follow-the-Perturbed-Leader $\ell_1$ stability bound under $\mathrm{Exp}(\eta)^N$ perturbations and batched static FTPL regret bounds. |
| `Papers/arxiv_2604_17686/BatchedControl.lean` | Section III & Appendix B (Algorithm 1, Lemma 7, Lemma 12) | Batching schedule, canonical batch size $H = \lceil \ln(2\kappa)/(-\ln(1-\gamma)) \rceil$, piecewise-constant affine feedback dynamics, uniform state bound $D_x$, and closed-loop transition product unrolling. |
| `Papers/arxiv_2604_17686/MainRegret.lean` | Section IV & Appendix C (Theorem 8) | Geometric series bounds, intra-batch tracking error estimates, expected Term $(B)$ tracking cost bound, and the $\mathcal{O}(\sqrt{T})$ expected steady-state regret bounds (`expected_batched_control_regret_le_sqrtT`, `expected_batched_control_regret_le_sqrtT_of_gradient_bound`, and `expected_batched_control_regret_le_rebalanced`). |
| `Papers/arxiv_2604_17686/DisturbancesAndSimulations.lean` | Section II (Remark 1), Section V & Appendix A | Decoupled affine control and superposition $x_t = \bar x_t + x^d_t$ under non-zero disturbances, finite-bank approximate minimization reduction, Remark 1 non-convexity witness (`not_convex_closedLoopSteadyStates_witness`), concrete $3 \times 3$ / $3 \times 2$ LTI system non-vacuity witness, and sharp constant witnesses. |
