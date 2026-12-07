# StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large Language Models (`arXiv:2604.15416v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, assumptions, algorithms, convergence bounds, lower bounds, stationarity reductions, and supporting optimizer properties from `arxiv.tex` (`arXiv:2604.15416v2`). All formal proofs rely strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large Language Models*
- **Author(s)**: Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou, Tong Zhang
- **Copyright**: Copyright © 2026 Dingzhi Yu, Rui Pan, Yuxing Liu, Difan Zou, Tong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.15416 (`arXiv:2604.15416v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms and completeness**: Every compiled mathematical assumption, definition, proposition, lemma, theorem, and corollary in `arXiv:2604.15416v2` is formalized inside `namespace Papers.arxiv_2604_15416` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor literal statement discrepancies (`thm:oco-lower-bound`, `thm:nonconvex-bound`, and `thm:nonconvex-bound-unif`) are formally refuted by standard-Lean-axiom counterexamples in [`Counterexamples.lean`](Papers/arxiv_2604_15416/Counterexamples.lean) and proved in their repaired forms; see [Formalization Notes](#formalization-notes).
- **Formalization conventions and proof notes**:
  - In `prop:unbiased-sign` (`arxiv.tex:102-104`) and `prop:unbiased-sign-conversion` (`arxiv.tex:1019-1024`), the text abbreviates the bounding precondition as `G ⪰ x` and `σ_t ⪰ m_t`; following `def:stochastic-sign` (`arxiv.tex:93-98`) and the coordinate probability identity (`arxiv.tex:107`), the formalized theorems state the exact coordinatewise absolute-value hypothesis `∀ i, |x i| ≤ G i` (respectively `∀ i, |m i| ≤ σ i`).
  - In the intermediate online-to-batch display of `thm:convex-upper-bound` (`arxiv.tex:1272`), the preprint drops a `1 / T` factor in front of `∑_{t=1}^T ⟨∂f(x_t), x_t - x_*⟩`; our proof in [`ConvexUpper.lean`](Papers/arxiv_2604_15416/ConvexUpper.lean) retains the `1 / T` factor cleanly throughout.
  - **Empirical & narrative sections**: Section 3 (`arxiv.tex:231-637`, excluding the formalized `alg:practical-stosignsgd`, `alg:sign-conversion`, and variance/SNR equations at `arxiv.tex:636`), Section 4 (`Conclusion`, `arxiv.tex:638-640`), and Appendices A, B.1–B.3, B.4.2–B.4.3, and B.5 (`arxiv.tex:647-1014`, `1031-1072`) present related-work commentary, LLM fine-tuning and FP8/FP4 pretraining benchmarks, CIFAR-10 experiments, hyperparameter tables, and training/ablation plots (`fig:convex`–`fig:gpt2fp8v2`) without mathematical theorem claims.

## Module Architecture

### Reusable Shared Foundations (`PaperLib/`)

Three paper-independent library modules were added under `PaperLib/Optimization/`:

- [`PaperLib/Optimization/WeightedProjection/Semidefinite.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/WeightedProjection/Semidefinite.lean): positive-semidefinite matrix-weighted projections `Optimization.weightedSemidefProj` via Tikhonov regularization, Hazan–Agarwal–Kale Pythagorean inequalities (`weightedNormSq_weightedSemidefProj_sub_le`), Borel measurability (`measurable_weightedSemidefProj`), diagonal box reduction (`weightedSemidefProj_diagonal_box`), and non-vacuity/sharpness witnesses.
- [`PaperLib/Optimization/NonsmoothOptimization/RandomScaling.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonsmoothOptimization/RandomScaling.lean): line-segment fundamental theorem of calculus predicate `NonsmoothOptimization.IsLineIntegralGradient`, Zhang–Cutkosky exponential random scaling Taylor identity (`integral_sub_expMeasure_eq`), and Cutkosky–Mehta–Orabona uniform line-segment FTC identity (`integral_lineSegment_uniformMeasure_eq`), with quadratic witness and exponential counterexample.
- [`PaperLib/Optimization/OnlineConvex/LinearLowerBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/OnlineConvex/LinearLowerBound.lean): Rademacher absolute-sum Khintchine lower bound (`sqrt_div_sqrt_two_le_expect_rademacher_abs_sum`) and Orabona's online linear optimization expected and deterministic regret lower bounds (`olo_expected_regret_lower_bound_compact`, `olo_deterministic_regret_lower_bound_compact`).

### Paper Formalization (`Papers/arxiv-2604.15416/`)

- [`Papers/arxiv-2604.15416.lean`](Papers/arxiv_2604_15416/): umbrella module re-exporting all eleven submodules.
- [`Defs.lean`](Papers/arxiv_2604_15416/Defs.lean): `ℓ_p` balls/boxes (`lpBall`, `boxBall`) and Hölder helpers over `Convex.lpNorm`, standing assumptions (`IsConvexDomain`, `HasConvexMinimizer`, `IsSubgradientAt`, `IsWellBehaved`, `HasCoordGradHistBound`), and technical lemmas (`sum_one_div_sqrt_le`, `expMeasure_moment_eq`, `expect_l1Norm_sum_martingale_le`).
- [`StochasticSign.lean`](Papers/arxiv_2604_15416/StochasticSign.lean): uniform cube measure `unifCubeMeasure` (with scoped `IsProbabilityMeasure` instance), stochastic sign operator `stochasticSign`, unbiasedness (`integral_stochasticSign_coord`), coordinate/total variance and RMS SNR formulas, sign conversion (`generalOptimizerStep`, `signConversionStep`, `prop_unbiased_sign_conversion`), and practical algorithms (`practicalStoSignSGDStep` through `stoSignSGDv2Step`, built over `Optimization.hadamardProd` and `Optimization.coordMax`).
- [`ConvexLower.lean`](Papers/arxiv_2604_15416/ConvexLower.lean): shifted hypercubes `boxAround`, OLO lower bound (`lem_olo_lower_bound`), repaired coordinate-wise OCO lower bound (`thm_oco_lower_bound`), and main convex lower bound (`thm_lower_bound`, `thm_lower_bound_of_mem`, `thm_lower_bound_deterministic` using exact `sSup (· '' X)` regret).
- [`ConvexUpperBase.lean`](Papers/arxiv_2604_15416/ConvexUpperBase.lean): Online StoSignSGD (`onlineStoSignSGDStep`, `onlineStoSignSGDTrajFrom`, `onlineStoSignSGDTraj`), trajectory measurability, and deterministic weighted-projection telescoping bounds (`onlineStoSignSGDTrajFrom_telescoping`).
- [`ConvexUpperSCO.lean`](Papers/arxiv_2604_15416/ConvexUpperSCO.lean): prefix-unbiasedness helpers (`integral_traj_inner_eq`), SCO convergence (`thm_convex_upper_bound`), and OCO pseudo-regret (`thm_oco_bound_pseudo`, `thm_oco_bound_pseudo_linear`).
- [`ConvexUpper.lean`](Papers/arxiv_2604_15416/ConvexUpper.lean): ghost-iterate expected regret (`thm_oco_bound_expected` with uncoupled runs for both step-size schedules, `thm_oco_bound`, `thm_oco_bound_oblivious`) and shifting-regret block lemmas (`oco_block_expected_regret_bound`, `oco_block_expected_regret_bound_const`).
- [`ConvexLowerAlg.lean`](Papers/arxiv_2604_15416/ConvexLowerAlg.lean): algorithm-level lower bound instantiation (`thm_lower_bound_alg_of_schedule`, `thm_lower_bound_alg`) on Online StoSignSGD (`onlineStoSignSGDTraj`).
- [`Stationarity.lean`](Papers/arxiv_2604_15416/Stationarity.lean): `(δ, ε)`-`ℓ_{p,q}`-stationarity (`lpStationarityMeasure`, `IsLpStationaryPoint`), uniform finite-support Goldstein stationarity (`goldsteinMeasure`), distributional Version-2 Goldstein stationarity (`goldsteinMeasureV2`), and Lipschitz reduction (`lem_reduction`, `cor_reduction_l1_linf_delta`).
- [`NonconvexExp.lean`](Papers/arxiv_2604_15416/NonconvexExp.lean): exponential-scaling StoSignSGD (`nonconvexDeltaTraj`, `nonconvexIterTraj`, `nonconvexBlockAvg`), one-step identity (`nonconvex_exp_step_identity`), general block-restarted rate (`nonconvex_bound_general`), and repaired main convergence theorem (`thm_nonconvex_bound`).
- [`NonconvexUnif.lean`](Papers/arxiv_2604_15416/NonconvexUnif.lean): uniform-scaling StoSignSGD (`nonconvexUnifDeltaTraj`, `nonconvexUnifIterTraj`, `nonconvexUnifEvalPoint`), FTC step identity (`nonconvex_unif_ftc_step`), block diameter/feasibility (`nonconvex_unif_diam_le`, `nonconvex_unif_feasible`), general rate (`nonconvex_bound_unif_general`), repaired `N = ⌈441 ‖L‖₁² / (4 ε²)⌉` theorem (`thm_nonconvex_bound_unif`), and literal-`N` `(17/9)ε` theorem (`thm_nonconvex_bound_unif_literal_N`).
- [`Counterexamples.lean`](Papers/arxiv_2604_15416/Counterexamples.lean): joint non-vacuity witnesses (`convex_upper_bound_nonvacuity`, `nonconvex_exp_nonvacuity`, `nonconvex_unif_nonvacuity`) and formal disproofs for the three statement discrepancies (`erratum_thm_oco_lower_bound_singleton`, `erratum_thm_nonconvex_bound_ceiling`, `erratum_thm_nonconvex_bound_unif_ceiling`).
- [Formalization Notes](#formalization-notes): detailed record of the three repaired statement discrepancies.

## Source-to-Lean Correspondence

| Compiled Source Item (`arxiv.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Assumptions 1–4 (`ass:convexity`, `ass:non-convexity`, `ass:coord-lipschitz`, `ass:well-behavedness`) | `IsConvexDomain`, `HasConvexMinimizer`, `IsWellBehaved`, `HasCoordGradHistBound` | `Defs.lean` |
| `def:stochastic-sign`, `prop:unbiased-sign` | `stochasticSign`, `integral_stochasticSign_coord`, `integral_mul_stochasticSign` | `StochasticSign.lean` |
| Variance & SNR formula (`arxiv.tex:636`) | `variance_stochasticSign_coord`, `variance_stochasticSign_total`, `rmsNorm` | `StochasticSign.lean` |
| `alg:sign-conversion`, `prop:unbiased-sign-conversion` | `generalOptimizerStep`, `signConversionStep`, `prop_unbiased_sign_conversion` | `StochasticSign.lean` |
| `alg:practical-stosignsgd`, `alg:practical-signsgd`–`alg:stosignsgdv2` | `practicalStoSignSGDStep`, `adamWStep`, `signAdamWStep`, `stoSignSGDv2Step`, `*_expect_eq` | `StochasticSign.lean` |
| `alg:online-stosignsgd`, `eq:online-stosignsgd`, `eq:convex-stosignsgd` | `onlineStoSignSGDStep`, `onlineStoSignSGDTrajFrom`, `onlineStoSignSGDTraj` | `ConvexUpperBase.lean` |
| `thm:convex-upper-bound` | `thm_convex_upper_bound` | `ConvexUpperSCO.lean` |
| `thm:oco-bound-pseudo` | `thm_oco_bound_pseudo`, `thm_oco_bound_pseudo_linear` | `ConvexUpperSCO.lean` |
| `thm:oco-bound-expected`, `thm:oco-bound` | `thm_oco_bound_expected`, `thm_oco_bound`, `thm_oco_bound_oblivious` | `ConvexUpper.lean` |
| `lem:olo-lower-bound` | `lem_olo_lower_bound`, `lem_olo_lower_bound_deterministic` | `ConvexLower.lean` |
| `thm:oco-lower-bound` (repaired + disproof) | `thm_oco_lower_bound`, `thm_oco_lower_bound_deterministic`, `erratum_thm_oco_lower_bound_singleton` | `ConvexLower.lean`, `Counterexamples.lean` |
| `thm:lower-bound` | `thm_lower_bound`, `thm_lower_bound_deterministic`, `thm_lower_bound_alg` | `ConvexLower.lean`, `ConvexLowerAlg.lean` |
| `def:stationary-point` | `lpStationarityMeasure`, `IsLpStationaryPoint` | `Stationarity.lean` |
| `alg:nonconvex-stosignsgd`, `thm:nonconvex-bound` (repaired + disproof) | `nonconvexDeltaTraj`, `nonconvexIterTraj`, `thm_nonconvex_bound`, `erratum_thm_nonconvex_bound_ceiling` | `NonconvexExp.lean`, `Counterexamples.lean` |
| `lem:sqrt-sum`, `lem:exp-moments`, `lem:coordinate-variance` | `sum_one_div_sqrt_le`, `expMeasure_moment_eq`, `expect_l1Norm_sum_martingale_le` | `Defs.lean` |
| `lem:projection`, `lem:random-taylor-expansion` | `Optimization.weightedNormSq_weightedSemidefProj_sub_le`, `NonsmoothOptimization.integral_sub_expMeasure_eq` | `PaperLib/Optimization/...` |
| `def:stationary-point-as`, `def:stationary-point-as-v2` | `goldsteinMeasure`, `IsGoldsteinStationaryPoint`, `goldsteinMeasureV2`, `IsGoldsteinStationaryPointV2` | `Stationarity.lean` |
| `alg:nonconvex-stosignsgd-uniform`, `thm:nonconvex-bound-unif` (repaired + literal + disproof) | `nonconvexUnifDeltaTraj`, `thm_nonconvex_bound_unif`, `thm_nonconvex_bound_unif_literal_N`, `erratum_thm_nonconvex_bound_unif_ceiling` | `NonconvexUnif.lean`, `Counterexamples.lean` |
| `lem:reduction`, `cor:reduction-l1-linf-delta` | `lem_reduction`, `cor_reduction_l1_linf_delta` | `Stationarity.lean` |

## Verification

Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) via scoped `lake build`, `runLinter --no-build` (which audits axioms), and `module-system`.

## Formalization Notes

This section records three statement-level discrepancies identified in `arxiv.tex` (`arXiv:2604.15416v2`, *StoSignSGD: Unbiased Structural Stochasticity Fixes SignSGD for Training Large Language Models*), together with standard-Lean-axiom counterexamples in [`Counterexamples.lean`](Papers/arxiv_2604_15416/Counterexamples.lean) and their repaired theorem statements in [`ConvexLower.lean`](Papers/arxiv_2604_15416/ConvexLower.lean), [`NonconvexExp.lean`](Papers/arxiv_2604_15416/NonconvexExp.lean), and [`NonconvexUnif.lean`](Papers/arxiv_2604_15416/NonconvexUnif.lean).

---

### 1. Domain Inclusion Direction and Expectation in `thm:oco-lower-bound` (`arxiv.tex:1366-1371`)

- **Compiled statement (`arxiv.tex:1366-1371`, `arXiv:2604.15416v2`)**:
  Assumes that $\mathcal{X} \subseteq \mathbb{R}^d$ is "contained within a hypercube of side length $D_\infty$, i.e., $\sup_{\mathbf{x},\mathbf{x}'\in\mathcal{X}} \|\mathbf{x}-\mathbf{x}'\|_\infty \le D_\infty$", and asserts that for any (possibly randomized) online algorithm $\mathcal{A}$ producing $\mathbf{x}_t \in \mathcal{X}$, there exist loss vectors $\{\mathbf{g}_t\}_{t\in[T]}$ with $|g_{t,i}| \le L_i$ and $\mathbf{x} \in \mathcal{X}$ such that
  $$\textnormal{Regret}_T(\mathbf{x}) = \sum_{t=1}^T \langle \mathbf{g}_t, \mathbf{x}_t - \mathbf{x} \rangle \ge \frac{D_\infty \|\mathbf{L}\|_1 \sqrt{2T}}{4}$$
  (the prose mentions "expected regret", while the displayed formula omits $\mathbb{E}[\cdot]$).
- **Discrepancy**:
  Every subset contained in a single point—in particular $\mathcal{X} = \{\mathbf{0}\}$—has $\sup_{\mathbf{x},\mathbf{x}'\in\mathcal{X}} \|\mathbf{x}-\mathbf{x}'\|_\infty = 0 \le D_\infty$ and lies inside $[-D_\infty/2, D_\infty/2]^d$, yet any algorithm playing $\mathbf{x}_t = \mathbf{0}$ against any competitor $\mathbf{x} \in \{\mathbf{0}\}$ incurs regret $0 < D_\infty \|\mathbf{L}\|_1 \sqrt{2T}/4$. The proof at `arxiv.tex:1375` immediately specializes to the hypercube $\mathcal{X} = [-D_\infty/2, D_\infty/2]^d$, so the intended lower-bound assumption is that $\mathcal{X}$ *contains* a translated hypercube of side length $D_\infty$ (and, for randomized algorithms, that the lower bound holds in expectation).
- **Counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_2604_15416.erratum_thm_oco_lower_bound_singleton` exhibits $d = 1$, $T = 1$, $D_\infty = 1$, $\mathbf{L} = (1)$, $\mathcal{X} = \{\mathbf{0}\}$, and deterministic play $\mathbf{x}_t = \mathbf{0}$, verifying `IsConvexDomain X 1` and `X ⊆ boxAround 0 (1 / 2)` while refuting the existence of $\mathbf{g}$ and $\mathbf{x}^* \in \mathcal{X}$ with regret $\ge \sqrt{2}/4$.
- **Repaired formalization (`ConvexLower.lean`, `ConvexLowerAlg.lean`)**:
  `Papers.arxiv_2604_15416.thm_oco_lower_bound`, `Papers.arxiv_2604_15416.thm_oco_lower_bound_of_isBounded`, and `Papers.arxiv_2604_15416.thm_oco_lower_bound_deterministic` assume `boxAround x₀ (DInf / 2) ⊆ X` (a translated hypercube of side length $D_\infty$ contained in $\mathcal{X}$) and establish the expected (respectively deterministic) regret lower bound $\ge D_\infty \|\mathbf{L}\|_1 \sqrt{2T} / 4$ without assuming coordinate decoupling of the online algorithm. The main lower bound `thm:lower-bound` (`thm_lower_bound`, `thm_lower_bound_alg`) specializes to $\mathcal{X} = [-D_\infty/2, D_\infty/2]^d$, where both inclusion directions hold.

---

### 2. Complexity Constant `39326` and Ceiling Conditions in `thm:nonconvex-bound` (`arxiv.tex:216-226, 1441-1447`)

- **Compiled statement (`arxiv.tex:216-226`, `arXiv:2604.15416v2`)**:
  Sets
  $$K = \left\lceil \frac{7\sqrt{14}\Delta_f \delta^{1/2}}{2\varepsilon^{3/2}} \right\rceil, \qquad N = \left\lceil 751 \|\mathbf{L}\|_1^2 \varepsilon^{-2} \right\rceil$$
  and claims unconditionally that $T = KN \le 39326 \Delta_f \|\mathbf{L}\|_1^2 \delta^{1/2} \varepsilon^{-7/2}$.
- **Discrepancy**:
  1. In `arxiv.tex:1441-1446`, the constant $39326$ comes from multiplying $4 \cdot \frac{7\sqrt{14}}{2}$ by the unrounded coefficient $\frac{49(33+20\sqrt{2})}{4} \approx 750.732$, giving $\approx 39325.80 < 39326$ (note also that `arxiv.tex:1441,1446` prints $/16$ in the denominator of that display, whereas $/4$ matches $750.732$ and the $\frac{2}{7}\varepsilon$ budget). Using the theorem's rounded integer $751$ instead yields $4 \cdot \frac{7\sqrt{14}}{2} \cdot 751 = 10514\sqrt{14} \approx 39339.79 > 39326$.
  2. Applying $\lceil x \rceil \le 2x$ to both ceilings requires both ceiling arguments $a_K = \frac{7\sqrt{14}\Delta_f \delta^{1/2}}{2\varepsilon^{3/2}}$ and $a_N = 751 \|\mathbf{L}\|_1^2 \varepsilon^{-2}$ to satisfy $a_K \ge 1$ and $a_N \ge 1$; for small $\Delta_f$ or $\|\mathbf{L}\|_1$ (or large $\varepsilon$), $KN \ge 1$ exceeds the right-hand side.
- **Counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_2604_15416.erratum_thm_nonconvex_bound_ceiling` constructs a smooth $1$-dimensional Gaussian objective $f(x) = \Delta_f \exp(-(x_0/100)^2)$ with $\Delta_f = 76361/1000000$, $L_1 = 1000/27404$, $\delta = 1$, and $\varepsilon = 1$, satisfying all problem hypotheses of `thm:nonconvex-bound` and even $1 < a_K$ and $1 < a_N$, for which $K = 2$, $N = 2$, and $39326 \Delta_f \|\mathbf{L}\|_1^2 \delta^{1/2} \varepsilon^{-7/2} < 4 = KN$.
- **Repaired formalization (`NonconvexExp.lean`)**:
  `Papers.arxiv_2604_15416.thm_nonconvex_bound` keeps the exact parameter definitions $K$ and $N$ from `thm:nonconvex-bound`, proves $(\delta,\varepsilon)$-$\ell_{1,\infty}$-stationarity, establishes the unconditional ceiling bound $KN \le (a_K + 1)(a_N + 1)$, and establishes the sharp constant bound $KN \le 39340 \Delta_f \|\mathbf{L}\|_1^2 \delta^{1/2} \varepsilon^{-7/2}$ whenever $1 \le a_K$ and $1 \le a_N$.

---

### 3. Inner Block Size `81/4` vs. `441/4` and Unconditioned `1323` Bound in `thm:nonconvex-bound-unif` (`arxiv.tex:1507-1517, 1587-1589`)

- **Compiled statement (`arxiv.tex:1507-1517`, `arXiv:2604.15416v2`)**:
  Sets
  $$K = \left\lceil \frac{3\Delta_f}{\varepsilon\delta} \right\rceil, \qquad N = \left\lceil \frac{81\|\mathbf{L}\|_1^2}{4\varepsilon^2} \right\rceil$$
  and claims $(\delta,\varepsilon)$-$\ell_{1,\infty}$-Goldstein stationarity alongside the unconditional bound $T = KN \le 1323 \Delta_f \|\mathbf{L}\|_1^2 \delta^{-1} \varepsilon^{-3}$.
- **Discrepancy**:
  1. With $N = \lceil 81 \|\mathbf{L}\|_1^2 / (4\varepsilon^2) \rceil$, the bound `eq:pre-bound-as` (`arxiv.tex:1564-1566`) gives $\frac{\Delta_f}{\delta K} + \frac{7\|\mathbf{L}\|_1}{\sqrt{N}} \le \frac{1}{3}\varepsilon + \frac{14}{9}\varepsilon = \frac{17}{9}\varepsilon > \varepsilon$. In the proof at `arxiv.tex:1588`, the authors actually choose $N = \lceil \frac{441}{4}\|\mathbf{L}\|_1^2 \varepsilon^{-2} \rceil$, which makes $\frac{7\|\mathbf{L}\|_1}{\sqrt{N}} \le \frac{2}{3}\varepsilon$, yields total error $\frac{1}{3}\varepsilon + \frac{2}{3}\varepsilon = \varepsilon$, and produces the complexity factor $4 \cdot 3 \cdot \frac{441}{4} = 1323$ in `arxiv.tex:1514`.
  2. Just as in `thm:nonconvex-bound`, the inequality $KN \le 1323 \Delta_f \|\mathbf{L}\|_1^2 \delta^{-1} \varepsilon^{-3}$ requires $1 \le \frac{3\Delta_f}{\varepsilon\delta}$ and $1 \le \frac{441\|\mathbf{L}\|_1^2}{4\varepsilon^2}$ so that $\lceil x \rceil \le 2x$ applies to both ceilings.
- **Counterexample (`Counterexamples.lean`)**:
  `Papers.arxiv_2604_15416.erratum_thm_nonconvex_bound_unif_ceiling` exhibits $f(x) = \exp(-(x_0/10)^2)$ in $d = 1$ with $\Delta_f = 1$, $L_1 = 1$, $\delta = 1$, and $\varepsilon = 20$ satisfying all problem hypotheses of `thm:nonconvex-bound-unif`, where $K = 1$, $N_{\mathrm{lit}} = \lceil 81/1600 \rceil = 1$, and $N_{\mathrm{rep}} = \lceil 441/1600 \rceil = 1$, yet $1323 \Delta_f \|\mathbf{L}\|_1^2 \delta^{-1} \varepsilon^{-3} = 1323 / 8000 < 1 = KN$ for both $N_{\mathrm{lit}}$ and $N_{\mathrm{rep}}$.
- **Repaired formalization (`NonconvexUnif.lean`)**:
  `Papers.arxiv_2604_15416.thm_nonconvex_bound_unif` formalizes Algorithm 3 with the proof's parameter choice $N = \lceil 441\|\mathbf{L}\|_1^2 / (4\varepsilon^2) \rceil$, establishing $(\delta,\varepsilon)$-Goldstein stationarity together with the unconditional $(a_K + 1)(a_N + 1)$ ceiling bound and the conditional $1323$ complexity bound under $1 \le \frac{3\Delta_f}{\varepsilon\delta}$ and $1 \le \frac{441\|\mathbf{L}\|_1^2}{4\varepsilon^2}$. In addition, `Papers.arxiv_2604_15416.thm_nonconvex_bound_unif_literal_N` proves the sharp $(\delta, \frac{17}{9}\varepsilon)$-Goldstein stationarity guarantee for the literal statement's $N = \lceil 81\|\mathbf{L}\|_1^2 / (4\varepsilon^2) \rceil$.
