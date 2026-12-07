# Universal Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zimeng Wang and Alp Yurtsever, *Universal Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation* (`arXiv:2605.05944v1`).

## Formalization Notes

All items below concern compiled statements in `main.tex` (`arXiv:2605.05944v1`, *Universal Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation* by Zimeng Wang and Alp Yurtsever). Every counterexample and repair is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine Hilbert-space composite problems (`H = ℝ`, $f(x) = x$, $h = \iota_{[0, 1]}$).

### Statement Discrepancies at the $t = 1$ Boundary (Repaired)

#### 1. Deterministic $G$-Lipschitz Corollaries Fail at $t = 1$ (`\label{cor:cvx-ns-deter}` and `\label{cor:lip-acc-deter}`)

- **Source locations**: `\label{cor:cvx-ns-deter}` (`main.tex:886-891`, `arXiv:2605.05944v1`) and `\label{cor:lip-acc-deter}` (`main.tex:1266-1271`, `arXiv:2605.05944v1`).
- **Note**: Both corollaries assert $F(\bar{x}_t) - F^* \lesssim \sqrt{\log t} / \sqrt{t}$ (for Algorithm 1) and $F(y_{t+1}) - F^* \lesssim \sqrt{\log t} / \sqrt{t}$ (for Algorithm 2, under $\eta > \sqrt{2}D/2$) for all $t \ge 1$. At $t = 1$, $\log 1 = 0$, so the stated upper bound evaluates identically to $0$ regardless of the hidden constant $C$. However, on the 1-dimensional convex composite problem $H = \mathbb{R}$, $f(x) = x$ ($G = 1$), $h = \iota_{[0,1]}$, $x_0 = z_0 = 1$, $x^* = 0$, $F^* = 0$, $\gamma = 2$, $\eta = 1$, $D = 1$ (which satisfies $\eta = 1 > \sqrt{2}/2$), all standing assumptions (`ass:seq-bd`, `ass:z-bd`) hold and the first step lands at $\bar{x}_1 = x_1 = 1/2$ and $y_2 = z_1 = 1/2$, giving strictly positive objective gap $F(\bar{x}_1) - F^* = 1/2 > 0$ and $F(y_2) - F^* = 1/2 > 0$.
- **Counterexamples (`Papers/arxiv_2605_05944/Counterexamples.lean`)**:
  - `Papers.arxiv_2605_05944.counterexample_cor_cvx_ns_deter_t1`
  - `Papers.arxiv_2605_05944.counterexample_cor_lip_acc_deter_t1`
- **Repairs**:
  - **Restricted horizon ($t \ge 2$)**: Exact paper rate $\sqrt{\log t / t}$ proved for all $t \ge 2$ (`adaProx_det_convex_lipschitz_rate` in `Convex.lean` and `accAdaProx_det_convex_lipschitz_rate` in `Accelerated.lean`).
  - **Shifted-logarithm full horizon ($t \ge 1$)**: Shifted upper bounds with $\sqrt{\log(1 + t) / t}$ (`adaProx_det_convex_lipschitz_rate_all_t`) and $\sqrt{\log(1 + t^3) / t}$ (`accAdaProx_det_convex_lipschitz_rate_all_t`) proved for all $t \ge 1$.

#### 2. Stochastic $G$-Lipschitz Theorems Lack $(t, \sigma)$-Uniformity at $t = 1$ (`\label{thm:stoch-convex-nonsmooth}` and `\label{thm:cvx-lip-acc}`)

- **Source locations**: `\label{thm:stoch-convex-nonsmooth}` (`main.tex:776-782` and step `eq:stoc-S-lip` at `main.tex:836`, `arXiv:2605.05944v1`) and `\label{thm:cvx-lip-acc}` (`main.tex:1152-1157` and step `eq:S-final-lip-acc` at `main.tex:1247`, `arXiv:2605.05944v1`).
- **Note**: Both theorems state bounds of order $\lesssim (1 + \sigma)\sqrt{\log((1 + \sigma^2) t) / t}$ and $\lesssim (1 + \sigma)\sqrt{\log((1 + \sigma^2) t^3) / t}$ for all $t \ge 1$, treating $\lesssim$ as hiding a constant independent of $(t, \sigma)$ (and Section 4, `main.tex:699`, derives the deterministic corollaries by specializing $\sigma = 0$). At $t = 1$:
  1. When $\sigma = 0$ (deterministic oracle on a singleton probability space), $\log((1 + 0^2)\cdot 1) = 0$, while $\mathbb{E}[F(\bar{x}_1) - F^*] = 1/2 > 0$ and $\mathbb{E}[F(y_2) - F^*] = 1/2 > 0$.
  2. Even under strictly positive variance $\sigma > 0$ on a fixed bounded problem and probability space (`Bool` with symmetric Bernoulli noise $\pm \sigma$ at step $0$, for $\sigma \in (0, 1/2]$), $\mathbb{E}[F(\bar{x}_1) - F^*] = \mathbb{E}[F(y_2) - F^*] = 1/2$, whereas $(1+\sigma)\sqrt{\log(1+\sigma^2)} \to 0$ as $\sigma \to 0^+$. Hence no constant $C$ independent of $\sigma$ satisfies either bound at $t = 1$ uniformly over $\sigma > 0$.
  - In the source proofs, the absorption $1 \lesssim (1 + \sigma)\sqrt{t \log((1 + \sigma^2) t)}$ (`main.tex:836`) and $1 \lesssim (1 + \sigma) t^{3/2} \sqrt{\log((1 + \sigma^2) t^3)}$ (`main.tex:1247`) is valid for $t \ge 2$ (where $\log((1+\sigma^2) t) \ge \log 2 > 0$) or when replacing the log argument by $1 + (1 + \sigma^2) t$ (resp. $1 + (1 + \sigma^2) t^3$).
- **Counterexamples (`Papers/arxiv_2605_05944/Counterexamples.lean`)**:
  - `Papers.arxiv_2605_05944.counterexample_thm_stoch_convex_nonsmooth_t1` ($\sigma > 0$ uniform refutation) and `counterexample_thm_stoch_convex_nonsmooth_t1_sigma_zero` ($\sigma = 0$)
  - `Papers.arxiv_2605_05944.counterexample_thm_cvx_lip_acc_t1` ($\sigma > 0$ uniform refutation) and `counterexample_thm_cvx_lip_acc_t1_sigma_zero` ($\sigma = 0$)
- **Repairs**:
  - **Restricted horizon ($t \ge 2$, $\sigma \ge 0$)**: Exact paper RHS with explicit closed-form constants (`cvxLipConst`, `accLipConst`) independent of $(t, \sigma)$ proved in `adaProx_stoch_convex_lipschitz_rate` (`Convex.lean`) and `accAdaProx_stoch_convex_lipschitz_rate` (`Accelerated.lean`).
  - **Shifted-logarithm full horizon ($t \ge 1$, $\sigma \ge 0$)**: Proved with $\log(1 + (1 + \sigma^2) t)$ in `adaProx_stoch_convex_lipschitz_rate_all_t` and $\log(1 + (1 + \sigma^2) t^3)$ in `accAdaProx_stoch_convex_lipschitz_rate_all_t`.

### Formalization Notes on Hypotheses

- **Unused stochastic assumption in deterministic accelerated corollaries (`\label{cor:lip-acc-deter}` at `main.tex:1267` and `\label{cor:smooth-acc-deter}` at `main.tex:1365`)**: Both corollary statements in the text invoke Assumption `ass:bd-stoch` even though they apply deterministic exact gradients $g_k = \nabla f(x_k)$ (matching Table 1 at `main.tex:168, 174`, which lists only Assumption `ass:z-bd` and $\eta > \sqrt{2}D/2$). The formalized deterministic corollaries omit probability-space and stochastic-oracle hypotheses cleanly.
- **Degenerate variance $\sigma = 0$ (`\label{ass:bd-stoch}`, `main.tex:521`)**: Although Assumption `ass:bd-stoch` states $\sigma > 0$, all stochastic proofs remain valid for $\sigma \ge 0$ (consistent with the paper's $\sigma = 0$ reduction remark at `main.tex:699`). All stochastic theorems in the formalization allow $0 \le \sigma$.

## Source & Attribution

- **Title**: *Universal Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation*
- **Author(s)**: Zimeng Wang, Alp Yurtsever
- **Copyright**: Copyright © 2026 Zimeng Wang, Alp Yurtsever (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05944 (`arXiv:2605.05944v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, auxiliary lemmas, deterministic and stochastic convergence theorems, unconstrained reductions, edge-case counterexamples, repairs, and non-vacuity witnesses are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

This formalization covers **100% of the theoretical results in Sections 2–5** of `main.tex` (`arXiv:2605.05944v1`, up to `\label{rmk:nc-alg2}`), with four repaired $t = 1$ boundary discrepancies in the convex $G$-Lipschitz rates documented in `## Formalization Notes`. Section 6 (`sec:experiments`, `main.tex:1379-1529`) reports empirical Python/CVXPY numerical runs on MNIST and LIBSVM datasets and contains no mathematical theorems.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_05944.lean` | Top-level re-export umbrella (`public import` of all 12 modules) |
| `Papers/arxiv_2605_05944/ProximalRegularity.lean` | Optimal value $F^*$, subgradient/Lipschitz/smoothness bridges, proximal argmin characterization, nonexpansiveness, joint continuity, and strong measurability |
| `Papers/arxiv_2605_05944/SummationBounds.lean` | Scalar solvers (`lem:quadratic`, `lem:log`, `lem:sqrt-log`), lagged summation bounds (`lem:summation`), Abel summation, Markov bound, concave Jensen inequalities, and rate-comparison helpers |
| `Papers/arxiv_2605_05944/AdaptiveProxGrad.lean` | Algorithm 1 (`adaProxIter`, `adaProxScale`, `adaProxStepSize`, `adaProxModelGradMap`, `adaProxFullGradMap`, `adaProxAvgIter`), filtration adaptedness, and mini-batch variance reduction |
| `Papers/arxiv_2605_05944/AcceleratedProxGrad.lean` | Algorithm 2 (`accAdaProxX`, `accAdaProxY`, `accAdaProxZ`, `accAdaProxScale`, `accAdaProxGradMap`), Nesterov weight bounds, mirror optimality, and filtration adaptedness |
| `Papers/arxiv_2605_05944/Nonconvex.lean` | Section 3: nonconvex composite descent (`lem:F-descent`), deterministic bounded-gap and $O(1/t)$ rate (`lem:bd-F`, `thm:nc-deter`), stochastic inner-product bound (`lem:stoc-ip-sum`), high-probability rate (`thm:nc-stoc`), unit/increasing batch regimes |
| `Papers/arxiv_2605_05944/ConvexDescent.lean` | Section 4 descent (`lem:F-descent-cvx`: `compositeObj_proxGradStep_convex_{lipschitz,smooth}_descent`, `adaProx_convex_{lipschitz,smooth}_descent`) and shared trajectory, Abel-summation, stochastic setup, and ergodic-averaging infrastructure |
| `Papers/arxiv_2605_05944/Convex.lean` | Section 4.1: convex $G$-Lipschitz stochastic and deterministic rates (`thm:stoch-convex-nonsmooth`, `cor:cvx-ns-deter`), repaired for $t \ge 1$ (shifted log) and $t \ge 2$ (exact RHS) |
| `Papers/arxiv_2605_05944/ConvexSmooth.lean` | Section 4.2: convex $L$-smooth stochastic and deterministic rates (`thm:stoch-convex-smooth`, `coro:stoch-convex-smooth`) |
| `Papers/arxiv_2605_05944/AcceleratedDescent.lean` | Section 5 descent (`lem:F-descent-cvx-acc`), weighted stochastic inner-product bound (`lem:stoc-ip-sum-acc`), and accelerated telescoping helpers |
| `Papers/arxiv_2605_05944/Accelerated.lean` | Section 5.1: accelerated convex $G$-Lipschitz stochastic and deterministic rates (`thm:cvx-lip-acc`, `cor:lip-acc-deter`), repaired for $t \ge 1$ and $t \ge 2$ |
| `Papers/arxiv_2605_05944/AcceleratedSmooth.lean` | Section 5.2: accelerated convex $L$-smooth rates (`thm:smooth-acc`, `cor:smooth-acc-deter`) and unconstrained $h = 0$ scale growth analysis (`rmk:nc-alg2`) |
| `Papers/arxiv_2605_05944/Counterexamples.lean` | Standard-Lean-axioms $t = 1$ counterexamples for the four convex $G$-Lipschitz statements and joint non-vacuity witnesses (`nonvacuity_adaProx_det_and_stoch`, `nonvacuity_accAdaProx_det_and_stoch`) |

## Paper-to-Lean Result Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2605_05944` | Notes |
|:--- |:--- |:--- |
| Eq. (`main-prob`), `def:prox-h`, `def:grad-mapping`, `eq:prox-nonexpansive` | `optVal`, `proxGradStep_isMinOn_model`, `norm_gradMapping_sub_gradMapping_le`, `norm_proximalMap_sub_proximalMap_le` | Canonical `TauCeti` proximal carriers on general Hilbert space `H` |
| `lem:quadratic`, `lem:log`, `lem:sqrt-log` | `lemma_quadratic`, `lemma_log`, `lemma_sqrt_log` | Algebraic scalar inequality solvers |
| `lem:summation` (`eq:sqrt-bound`, `eq:log-bound`) | `lemma_summation_sqrt`, `lemma_summation_log` | Lagged adaptive denominator summation bounds |
| Algorithm `Alg:adaprox`, `ass:seq-bd`, `eq:var-bd` | `adaProxIter`, `adaProxScale`, `adaProxAvgIter`, `seq_bounded_of_dom_subset_closedBall`, `minibatch_noise_variance_le` | Bounded-domain sufficient condition and mini-batch orthogonal noise |
| `lem:F-descent` | `compositeObj_proxGradStep_descent`, `adaProx_smooth_descent` | General PG composite descent |
| `lem:bd-F`, `thm:nc-deter` | `adaProx_det_gap_le`, `adaProx_det_nonconvex_rate` | Nonconvex deterministic $O(1/t)$ gradient-mapping rate |
| `lem:stoc-ip-sum`, `thm:nc-stoc`, Section 3.2 Remark | `adaProx_stoch_inner_sum_le`, `adaProx_stoch_scale_le`, `adaProx_stoch_nonconvex_high_prob`, `adaProx_stoch_nonconvex_unit_batch`, `adaProx_stoch_nonconvex_inc_batch` | High-probability nonconvex rate without step-size surrogates; general, unit, and $b_k \ge \sigma\sqrt{k+1}$ batches |
| `lem:F-descent-cvx` (`eq:descent-lip`, `eq:descent-smooth`) | `compositeObj_proxGradStep_convex_lipschitz_descent`, `compositeObj_proxGradStep_convex_smooth_descent`, `adaProx_convex_lipschitz_descent`, `adaProx_convex_smooth_descent` | One-step convex composite descent inequalities (general PG and Algorithm 1) |
| `thm:stoch-convex-nonsmooth`, `cor:cvx-ns-deter` | `adaProx_stoch_convex_lipschitz_rate`, `adaProx_stoch_convex_lipschitz_rate_all_t`, `adaProx_det_convex_lipschitz_rate`, `adaProx_det_convex_lipschitz_rate_all_t` | Repaired at $t = 1$ (see `## Formalization Notes` and `Counterexamples.lean`) |
| `thm:stoch-convex-smooth`, `coro:stoch-convex-smooth` | `adaProx_stoch_convex_smooth_rate`, `adaProx_det_convex_smooth_rate` | Exact $\widetilde{O}(1/t + \sigma/\sqrt{t})$ and $O(1/t)$ rates for $t \ge 1$ |
| Algorithm `Alg:acc-adaprox`, `eq:alpha-property` | `accAdaProxX`, `accAdaProxY`, `accAdaProxZ`, `accAdaProxScale`, `nesterovWeight_le_add_two`, `sum_nesterovWeight_sq_le` | Reuses `TauCeti.nesterovWeight` |
| `lem:F-descent-cvx-acc`, `lem:stoc-ip-sum-acc` | `accAdaProx_convex_lipschitz_descent`, `accAdaProx_convex_smooth_descent`, `accAdaProx_stoch_inner_sum_le` | Accelerated descent and weighted stochastic inner-product bound |
| `thm:cvx-lip-acc`, `cor:lip-acc-deter` | `accAdaProx_stoch_convex_lipschitz_rate`, `accAdaProx_stoch_convex_lipschitz_rate_all_t`, `accAdaProx_det_convex_lipschitz_rate`, `accAdaProx_det_convex_lipschitz_rate_all_t` | Repaired at $t = 1$ (see `## Formalization Notes` and `Counterexamples.lean`) |
| `thm:smooth-acc`, `cor:smooth-acc-deter`, `rmk:nc-alg2` | `accAdaProx_stoch_convex_smooth_rate`, `accAdaProx_det_convex_smooth_rate`, `accAdaProxScale_sq_zero_reg`, `accAdaProxScale_sq_le_of_sum_grad_sq_le` | Accelerated $O(1/t^2 + \sigma \log(1 + \sigma t^{3/2})/\sqrt{t})$ rate and $h = 0$ scale growth |

## Indexing Convention (0-Based Lean vs. 1-Based Paper)

- **Algorithm 1**: `adaProxIter ... k` corresponds to $x_{k+1}$ (`k = 0` is initial point $x_1$), `adaProxScale ... k` corresponds to $S_{k+1}$ (`S 0 = γ`), `g k` corresponds to $g_{k+1}$, `∑ k ∈ range t` corresponds to $\sum_{k=1}^t$, and `adaProxAvgIter ... t` corresponds to $\bar{x}_t = \frac{1}{t}\sum_{k=1}^t x_{k+1}$.
- **Algorithm 2**: `accAdaProxY ... 0 = accAdaProxZ ... 0 = z₀` corresponds to $y_1 = z_1$, `accAdaProxScale ... 0 = γ` corresponds to $S_1$, `TauCeti.nesterovWeight k` corresponds to $\alpha_{k+1}$ (`nesterovWeight 0 = 1`), and `accAdaProxY ... t` corresponds to $y_{t+1}$.

## Formalization Context

As proved in `Papers/arxiv_2605_05944/Counterexamples.lean`, the unshifted $G$-Lipschitz logarithmic bounds in `\label{cor:cvx-ns-deter}`, and `\label{thm:cvx-lip-acc}` fail at $t = 1$ (where $\log 1 = 0$, and uniformly as $\sigma \to 0^+$ in the stochastic statements). The formalization ships standard-Lean-axioms disproofs of all four unshifted $t = 1$ bounds alongside two repairs: (i) the exact paper RHS valid for all $t \ge 2$, and (ii) a shifted-logarithm upper bound valid for all $t \ge 1$. Two minor unused-hypothesis remarks are also recorded in `## Formalization Notes`.

Joint satisfiability of all hypotheses across Algorithms 1 and 2 is witnessed by `Papers.arxiv_2605_05944.nonvacuity_adaProx_det_and_stoch` and `Papers.arxiv_2605_05944.nonvacuity_accAdaProx_det_and_stoch` on $H = \mathbb{R}$ with $f(x) = x$, regularizer $h = \iota_{[0, 1]}$, non-zero initial gap $F(x_0) - F^* = 1$, non-zero initial gradient mapping, and strictly positive noise variance $\sigma = 1/2$.
