# Multiscale Replay: A Robust Algorithm for Stochastic Variational Inequalities with a Markovian Buffer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Milind Nakul, Tianjiao
Li, and Ashwin Pananjady, *"Multiscale replay: A robust algorithm for stochastic variational
inequalities with a Markovian buffer"* (`arXiv:2601.01502`, compiled from
`main-paper-template.tex`). Each item cites the exact compiled
source location in `arXiv:2601.01502`, describes the mathematical discrepancy, points to a
compiling Lean counterexample on genuine mathematical carriers satisfying all standing assumptions
of the paper, and identifies the sharp amended statement proved under standard Lean axioms.

---

### 1. Generalized Strong Monotonicity vs. Lipschitz Constant (`\mu \leq \bar{L}`) on Constrained Sets

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 69–78
  (Eq. (3)), line 340 (`\bar{L} := L + \widetilde{L}_1`), and lines 692–696
  (the numerical bound in Section 7.2, proof of Theorem 1).
- **Note**: Step `(i)` of the numerical bound in Section 7.2 uses
  `\mu \leq \bar{L}` as an automatic consequence of the standing variational inequality
  assumptions. While global strong monotonicity `\langle F(x) - F(y), x - y \rangle \geq \mu \|x - y\|^2`
  together with `L`-Lipschitzness on a set with two distinct points implies `\mu \leq L \leq \bar{L}`,
  the weaker generalized strong monotonicity condition `\langle F(x), x - x^* \rangle \geq \mu \|x - x^*\|^2`
  at a boundary solution `x^* \in X` with `F(x^*) \neq 0` on a bounded convex set `X` allows `\mu`
  to be arbitrarily larger than `\bar{L}`.
- **Compiling counterexample**: `Papers.arxiv_2601_01502.erratum_mu_le_Lbar_counterexample`
  (`Papers/arxiv_2601_01502/MainConvergenceErrata.lean`): on `X = Set.Icc (0 : ℝ) 1` with
  `F(x) = x + 10`, `\widetilde{F}(x, \xi) = x + 10`, and boundary VI solution `x^* = 0`, `F` is
  `1`-Lipschitz, `\widetilde{F}` is `1`-Lipschitz (`\bar{L} = 2`), and `F` satisfies generalized
  strong monotonicity at `x^* = 0` with `\mu = 10 > \bar{L} = 2`.
- **Formalized statement**: `recursion_proposition`, `thm_main_error_schedule`, `thm_main_error`, and
  `thm_main_error_dynamic` include the explicit hypothesis `μ ≤ combinedLipschitz L L1Tilde`
  (discharged automatically in `corollary_GLM_1` via `glm_mu_le_lipschitz` and in `corollary_RL_1`
  via `Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue`).

---

### 2. Logarithmic Exponent Regime (`Q_0 \geq 1`) in Claim 1 and Theorem 1

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 341–362
  (Eq. (20), Theorem 1, Eq. (22)), lines 698–703
  (Claim 1), and line 866 (proof of Claim 1).
- **Note**: Equation (20) defines
  `p_k := 1 + (\log T_k)^{-1} \log Q_0` where
  `Q_0 := \mu^2 M \max\{1, D^2\} / (3 (6\sigma^2 + 4\|F(x^*)\|^2))`. Two regime issues arise when
  `Q_0 < 1` (i.e., when the noise variance `\sigma^2` or `\|F(x^*)\|^2` is large relative to
  `\mu^2 M \max\{1, D^2\}`):
  1. When `Q_0` is sufficiently small (`\log Q_0 < -(2 + \log T_k)`), `2 + p_k \log T_k < 0`, making
     both the step size `\eta_k` and the stochastic-error term in Eq. (22) negative;
     for sufficiently small `Q_0`, the entire right-hand side of Eq. (22) becomes
     strictly negative whereas `\mathbb{E}\|x_{T_k + 1}^{(k)} - x^*\|^2 \geq 0`.
  2. When `Q_0 \in (0, 1)`, `\log Q_0 < 0`, so `p_k` is strictly increasing in `k` rather than
     non-increasing as asserted at line 866 (`"p_k \leq p_1 since p_k is monotone across the
     epochs"`), which can cause Claim 1 to fail in Case II (`\tau_k \leq \tau_M`).
- **Compiling counterexamples**:
  - `Papers.arxiv_2601_01502.erratum_main_error_high_noise_counterexample`
    (`Papers/arxiv_2601_01502/MainConvergenceErrata.lean`): an i.i.d. Rademacher stochastic VI on
    `X = ℝ` satisfying Assumptions 1–5 and the buffer threshold of Theorem 1 for which the
    right-hand side of Eq. (22) at epoch `k = 2` is `< -1 < 0 ≤ LHS`.
  - `Papers.arxiv_2601_01502.erratum_claim_eta_nonmonotone_counterexample`
    (`Papers/arxiv_2601_01502/MainConvergenceErrata.lean`): a Markovian VI instance on `X = ℝ` with
    `Q_0 \in (1/2, 1)` satisfying Assumptions 1–5 and the buffer threshold of Theorem 1 yet
    violating Claim 1 at epoch `k = 2`.
- **Amended statements**:
  1. `claim_eta`, `thm_main_error_schedule`, `thm_main_error`, `thm_main_error_dynamic`,
     `corollary_GLM_1`, and `corollary_RL_1` include the explicit regime condition `1 ≤ Q₀` (ensuring
     `p_k ≥ 1` and non-increasing `p_k`).
  2. `recursion_proposition`, `recursion_proposition_schedule`, `claim_eta`, `thm_main_error_schedule`,
     `thm_main_error`, `thm_main_error_dynamic`, `corollary_GLM_1`, and `corollary_RL_1` include
     the explicit mixing-regime condition `C = 0 ∨ μ ≤ 18 * C` so that `\tau_M \geq 0` (the
     `0 < C < \mu / 18` regime with `\tau_M < 0` is documented in Item 8 below with its own
     compiling counterexample).

---

### 3. Deterministic-Error Rate Constant and Non-Integer `\alpha_k` Ceiling in Theorem 1

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 352–360
  (Eqs. (21)–(22)), lines 673–684 (Proposition 1),
  and lines 740–742 (bounding `R_1` in the proof of Theorem 1).
- **Note**:
  1. In Case I (`\alpha_k < 1`), the step-size schedule (21) caps `\eta_k` at
     `3\mu / (16(\zeta^2 + 16\bar{L}^2))`, which is strictly smaller than
     `3\mu / (8(\alpha_k + 1)(\zeta^2 + 16\bar{L}^2))`. Consequently, at line 741,
     `(1 + \eta_k \mu)^{-T_k}` cannot be upper-bounded by
     `(1 + 3\mu^2 / (8(\alpha_k + 1)(\zeta^2 + 16\bar{L}^2)))^{-T_k}` when `\alpha_k < 1`; the
     valid denominator across both Case I and Case II is `16(\alpha_k + 1)(\zeta^2 + 16\bar{L}^2)`.
  2. In Proposition 1 (lines 680–682, 990), the lookback parameter
     `\kappa \in \mathbb{N}` and summation upper limits `\alpha_k = \tau_M / \tau_k` must be
     integers; using `\lceil \alpha_k \rceil` yields the stochastic-error factor
     `(\lceil \alpha_k \rceil + 1)` (`\leq \alpha_k + 2`).
- **Compiling counterexample**:
  `Papers.arxiv_2601_01502.erratum_main_error_det_rate_counterexample`
  (`Papers/arxiv_2601_01502/MainConvergenceErrata.lean`): on `X = ℝ` with `F(x) = x`, `x^* = 0`,
  `x_1 = 1`, `D = 2`, and multiplicative-plus-additive Rademacher noise
  `\widetilde{F}(x, (b_1, b_2)) = (1 + 20\,\mathrm{sign}(b_1)) x + (\sigma / \sqrt{2})\,\mathrm{sign}(b_2)`
  at epoch `k = 30` (`B = 2^{30}`, `\alpha_k = 1/1000`), all standing assumptions of Theorem 1,
  all regime conditions (`1 \leq Q_0`, `\mu \leq \bar{L}`, `\mu \leq 18 C`, buffer bound), and
  Claim 1 hold simultaneously, yet `\mathbb{E}\|x_{T_k + 1}^{(k)} - x^*\|^2`
  strictly exceeds the unguarded right-hand side of Eq. (22) with denominator
  `8(\alpha_k + 1)(\zeta^2 + 16\bar{L}^2)`.
- **Formalized statement**: `recursion_proposition` uses `Nat.ceil α_k`, and `thm_main_error` (along
  with `thm_main_error_schedule`, `thm_main_error_dynamic`, `corollary_GLM_1`, and
  `corollary_RL_1`) proves the finite-time bound with deterministic-rate denominator
  `16 * (α_k + 1) * (ζ ^ 2 + 16 * Lbar ^ 2)` and stochastic factor `((Nat.ceil α_k : ℝ) + 1)`.

---

### 4. Stationary Spread, Tail Sum, and `c_0 \leq e^{-1}` in Lemma 4 and Theorem 2

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 394–427
  (Assumption 6, Theorem 2, Eqs. (27)–(28))
  and lines 1208–1237 (Lemma 4).
- **Note**: Three factors are omitted when coupling the skipped Markov trajectory
  `(\xi_{i\beta\tau_M})_{i=1}^T` to an i.i.d. stationary sequence `(\widetilde{\xi}_{i\beta\tau_M})_{i=1}^T`:
  1. **Scale factor `\Delta_\pi`**: Assumption 6
     (`\mathcal{W}_1(\delta_x P^{\tau_M}, \delta_y P^{\tau_M}) \leq c_0 \|x - y\|`) and
     `\widetilde{L}_2 / \widetilde{L}_1` (when rescaling `\Xi` and `\widetilde{F}` inversely) leave
     `c_0 \widetilde{L}_2 / \widetilde{L}_1` invariant while scaling `\|\xi - \widetilde{\xi}\|`;
     coupling a Markov step initialized at `x` against `\pi = \pi P^k` introduces the stationary
     spread `\Delta_\pi := \int_{\Xi \times \Xi} d(z_1, z_2)\,d(\pi \otimes \pi)(z_1, z_2)`.
  2. **Sequential coupling tail `(1 - c_0^\beta)^{-1}`**: Replacing coordinate `i` in `\widetilde{Z}_i`
     alters all subsequent coordinates `j > i` of the Markov trajectory, contributing a geometric
     tail `\sum_{m \geq 1} (c_0^\beta)^m = c_0^\beta / (1 - c_0^\beta)`.
  3. **Contraction base `c_0^\beta` vs. `e^{-\beta}`**: Multi-step contraction of `P^{\tau_M}` gives
     `c_0^\beta` rather than `e^{-\beta}` unless `c_0 \leq e^{-1}` (as in Lemma 4 of Mou et al.,
     2024, where `\tau_M` is defined as the `e^{-1}`-contraction time). Moreover, cancellation of
     `T` between the trajectory Lipschitz constant `3\widetilde{L}_2 / (T \widetilde{L}_1)` on `\ell_1^T`
     (or `\sqrt{T}` on `\ell_2^T` paired with `\sqrt{T}`-coupled `\mathcal{W}_1`) eliminates the
     spurious `\sqrt{T}` inflation in Eq. (27).
- **Compiling counterexamples**:
  `Papers.arxiv_2601_01502.erratum_emulate_iid_counterexample` and
  `Papers.arxiv_2601_01502.erratum_emulate_iid_counterexample_eighth`
  (`Papers/arxiv_2601_01502/EmulationIID.lean`): on a stationary 2-state reversible Markov chain on
  `\Xi = \{-100, 100\} \subset \mathbb{R}` with `X = \mathbb{R}`, `F(x) = x`,
  `\widetilde{F}(x, \xi) = x + \xi / 100`, `x^* = x_1 = 0`, `T = 4`, `\eta = 1/4`,
  `\beta = \log(4^{3/2}) = 3\log 2`, and `c_0 = e^{-1}`, all hypotheses of Theorem 2 and Eq. (28)
  hold, yet `|\mathbb{E}\|\Delta_5\| - \mathbb{E}\|\widetilde{\Delta}_5\||`
  strictly exceeds both `3 c_0 (\widetilde{L}_2 / \widetilde{L}_1) \sqrt{T} e^{-\beta}` and
  `3 c_0 \widetilde{L}_2 / (T \widetilde{L}_1)`.
- **Formalized statement**: `wasserstein_bound` proves the `1`-Wasserstein trajectory bound
  `T * Δ_π * (c₀ ^ β / (1 - c₀ ^ β))`, `thm_emulate_iid` proves both the sharp `T`-free bound
  `3 * Δ_π * (L2Tilde / L1Tilde) * (c₀ ^ β / (1 - c₀ ^ β))` and its `\sqrt{T}`-relaxed upper bound,
  and `corollary_emulate_iid` proves the `O(1/T)` bound under `c₀ ≤ Real.exp (-1)` and `2 ≤ T`.

---

### 5. Omitted `\sqrt{2}` Factor and Diameter vs. Norm Bound in Corollary 2

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 468–480
  (Corollary 2) vs. lines 1287, 1299, 1304 (Section 7.6).
- **Note**:
  1. Section 7.6 (line 1304) derives the Euclidean product-metric
     Lipschitz constant `\widetilde{L}_2 = \sqrt{2} \max(L_f D_a D_x + D_f + D_y, D_a)` from
     `(L_f D_a D_x + D_f + D_y)\|a_1 - a_2\| + D_a|y_1 - y_2|`, whereas the displayed statement of
     Corollary 2 (line 478) omits the `\sqrt{2}` factor (in addition to
     inheriting `\Delta_\pi` and `(1 - T^{-3/2})^{-1}` from Theorem 2).
  2. Line 468 (and line 1287) assumes `"X has an \ell_2 diameter of at most D_x"`
     (`\mathrm{diam}(X) \leq D_x`), whereas line 1299 substitutes the norm bound `\|x_t\| \leq D_x`
     into the intermediate Lipschitz bound in Section 7.6. When `0 \notin X`, `\mathrm{diam}(X) \leq D_x`
     does not imply `\|x\| \leq D_x` on `X`, and both the `\sqrt{2}`-unguarded and `\sqrt{2}`-guarded
     sample-Lipschitz bounds fail because the derivative term `L_f \|a_1\| \|x\| \|a_1 - a_2\|`
     scales with `\|x\|` rather than `\mathrm{diam}(X)`.
- **Compiling counterexamples**:
  - `Papers.arxiv_2601_01502.erratum_glm_2_sqrt2_counterexample`
    (`Papers/arxiv_2601_01502/GLM.lean`): for `d = 1`, `f = 0`, `D_a = D_y = 1`, `x = 0`,
    `\xi_1 = (1, 1)`, and `\xi_2 = (1/2, 1/2)`, `\|\widetilde{F}(0, \xi_1) - \widetilde{F}(0, \xi_2)\| = 3/4 > \sqrt{2}/2 = \max(0 + 0 + 1, 1)\,\|\xi_1 - \xi_2\|_2`.
  - `Papers.arxiv_2601_01502.erratum_glm_2_diam_counterexample`
    (`Papers/arxiv_2601_01502/GLM.lean`): for `d = 1`, `X = \{100 e_0\}` (closed and convex with
    `\mathrm{diam}(X) = 0 \leq D_x = 0`), `D_a = 1`, `D_y = 0`, `f(z) = \max(-1, \min(1, z - 100))`
    (`L_f = 1`, `\sup_{\|a\| \leq 1, x \in X} |f(\langle a, x \rangle)| = 1 \leq D_f = 1`),
    and `\xi_1 = (e_0, 0)`, `\xi_2 = ((99/100) e_0, 0)`, evaluating at `x = 100 e_0 \in X` gives
    `\|\widetilde{F}(x, \xi_1) - \widetilde{F}(x, \xi_2)\| = 99/100 > \sqrt{2}/100 = \sqrt{2}\max(L_f D_a D_x + D_f + D_y, D_a)\,\mathrm{dist}(\xi_1, \xi_2)`.
- **Formalized statement**: `glm_lipschitz2` and `corollary_GLM_2` assume `∀ x ∈ X, ‖x‖ ≤ D_x`
  (matching line 1299) and retain the exact `\sqrt{2}` factor from Section 7.6
  together with `\Delta_\pi` and `(1 - T^{-3/2})^{-1}`.

---

### 6. Stationary Weighting of the Feature Gram Matrix in Policy Evaluation (`Q_\pi = \Psi \Pi \Psi^\top` vs. `Q = \Psi \Psi^\top`)

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 216–232
  (Section 2.2) and lines 486–495 (Corollary 3).
- **Note**: Line 216 defines `Q_{i,j} := \langle \psi_i, \psi_j \rangle` using
  the unweighted Euclidean inner product on `\mathbb{R}^{|\mathcal{S}|}` (`Q = \Psi \Psi^\top`),
  while the projected Bellman operator `F(\theta) = \Psi \Pi (\Psi^\top \theta - r - \gamma P \Psi^\top \theta)`
  weights states by `\Pi = \mathrm{diag}(\pi)`. Because stationary `L^2(\pi)` contractivity of `P`
  holds under the `\Pi`-weighted inner product (`\|P u\|_\Pi \leq \|u\|_\Pi`), the Lipschitz and
  strong monotonicity moduli of `F` are `(1 + \gamma)\lambda_{\max}(Q_\pi)` and
  `(1 - \gamma)\lambda_{\min}(Q_\pi)` for the stationary-weighted Gram matrix
  `Q_\pi := \Psi \Pi \Psi^\top`, rather than unweighted `Q = \Psi \Psi^\top` when `\pi` is
  non-uniform.
- **Compiling counterexample**: `Papers.arxiv_2601_01502.erratum_rl_cov_matrix_counterexample`
  (`Papers/arxiv_2601_01502/PolicyEvaluationOperator.lean`): on a `2`-state ergodic Markov reward
  process (`\mathcal{S} = \mathrm{Fin}\,2`, `d = 1`, `\gamma = 1/2`) with strictly positive unique
  stationary distribution `\pi = (99/100, 1/100)` and feature `\psi(0) = 0`, `\psi(1) = 1`, the
  unweighted Gram matrix is `Q = [1]` (`\lambda_{\min}(Q) = 1`), yet
  `\langle F(1) - F(0), 1 - 0 \rangle = 199/20000 < (1 - \gamma)\lambda_{\min}(Q)\|1 - 0\|^2 = 1/2`.
- **Formalized statement**: `rlOperator_stronglyMonotone`, `rlOperator_lipschitz`, and
  `corollary_RL_1` are proved with `Q_\pi = rlWeightedGram π ψ` (`\Psi \Pi \Psi^\top`), alongside
  the amended Theorem 1 rate/ceiling constants and explicit optimal-point TV bias constant
  `CM = 2 * ((1 + γ) * D_ψ ^ 2 * D + D_ψ * Rbar) * C_TV`.

---

### 7. Unconstrained TD Iterate Proof (Lemma 5) and Sample-Lipschitz Constant (Lemma 6, Corollary 4)

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 487, 505–512
  (Corollary 4), lines 1346–1359 (Lemmas 5–6), and lines 1365–1442 (Section 7.7).
- **Note**:
  1. **Two-sided reward bound and Euclidean iterate bound in Lemma 5**:
     Lines 487, 506, and 1348 write one-sided `R(s, s') \leq \bar{R}` while lines 1332 and 1389 use
     `|R(s, s')| \leq \bar{R}` (otherwise arbitrarily negative rewards make `\|\widetilde{F}\|` and
     `\|\theta_T\|` unbounded). In addition, lines 1381–1386 replace `\psi(s_{t+1})^\top \Delta_t`
     by `\psi(s_t)^\top \Delta_t` and assert `\ell_\infty` non-expansiveness of
     `I - \eta(1 - \gamma)\psi(s_t)\psi(s_t)^\top` (which can exceed `1` in `\ell_\infty` operator
     norm for `d \geq 2`). Nevertheless, under two-sided `|R(s, s')| \leq \bar{R}` and `d \geq 1`,
     the conclusion `\|\theta_t\|_2 \leq D_\theta = (1 + \sqrt{d})(\|\theta_0\|_2 + \bar{R}/((1+\gamma)D_\psi))`
     of Lemma 5 is **true** (in fact `\|\theta_t\|_2 \leq 2(\|\theta_0\|_2 + \bar{R}/((1+\gamma)D_\psi)) \leq D_\theta`
     by direct Euclidean rank-one contraction of `I - \eta \psi(s_t)\psi(s_t)^\top`).
  2. **Third-coordinate coefficient `D_\psi` and `\sqrt{3}` in Lemma 6 and
     Corollary 4**: Lines 1437–1438 correctly bound
     `\|\widetilde{F}(\theta, \xi_t) - \widetilde{F}(\theta, \xi_{t'})\| \leq ((2+\gamma)D_\psi D_\theta + \bar{R})\|\psi(s_t) - \psi(s_{t'})\| + \gamma D_\psi D_\theta \|\psi(s_{t+1}) - \psi(s_{t'+1})\| + D_\psi |R(s_t, s_{t+1}) - R(s_{t'}, s_{t'+1})|`,
     but line 1440 takes `\widetilde{L}_2 = \sqrt{3}((2+\gamma)D_\psi D_\theta + \bar{R})`, omitting
     `D_\psi` inside `\max(\cdot, D_\psi)` (which dominates whenever `(2+\gamma)D_\psi D_\theta + \bar{R} < D_\psi`),
     and Corollary 4 (line 510) additionally drops `\sqrt{3}` (as well as
     `\Delta_\pi` and `(1 - T^{-3/2})^{-1}` from Theorem 2).
- **Compiling counterexample**: `Papers.arxiv_2601_01502.erratum_rl_lipschitz2_counterexample`
  (`Papers/arxiv_2601_01502/PolicyEvaluation.lean`): for `d = 1`, `\gamma = 1/2`, `D_\psi = 10`,
  `\bar{R} = 1`, `\theta_0 = \theta = 0` (`D_\theta = 2/15`), and bounded RL samples
  `z_1 = (10, 10, 1)`, `z_2 = (10, 10, -1)` (`\|z_1 - z_2\|_2 = 2`),
  `\|\widetilde{F}(0, z_1) - \widetilde{F}(0, z_2)\| = 20 > \sqrt{3}((2 + \gamma)D_\psi D_\theta + \bar{R})\|z_1 - z_2\|_2 = \sqrt{3}\cdot(26/3)`.
- **Formalized statement**: `lemma_theta_bound` proves both the dimension-free Euclidean bound
  `2 * (‖θ₀‖ + Rbar / ((1 + γ) * D_ψ))` and `rlThetaBound` under `|R| ≤ Rbar` and `1 ≤ d`;
  `lemma_RL_lipschitz2` proves sample-Lipschitzness with
  `rlSampleLipschitzConst = √3 * max ((2 + γ) * D_ψ * D_θ + Rbar) D_ψ`; and `thm_RL_emulate_iid`
  and `corollary_RL_2` establish the repaired i.i.d. emulation bounds for unconstrained TD learning.

---

### 8. Fast-Mixing / Small-Constant Regime (`0 < C < \mu / 18`, `\tau_M < 0`) in Theorem 1 and Claim 1

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, lines 300–325
  (Assumptions 4–5, Eqs. (17)–(18)), line 349 (Theorem 1), line 360
  (Eq. (22)), line 701 (Claim 1), and
  line 856 (proof of Claim 1).
- **Note**: Assumptions 4 and 5 assume only `C_M > 0` and `C_B > 0`, while
  Eq. (18) defines `\tau_M := \log(18 C / \mu) / \log(1 / \rho)` for
  `C := C_M / 40 + C_B`. Whenever `0 < C < \mu / 18`, `\tau_M < 0` and `\alpha_k = \tau_M / \tau_k < 0`,
  producing four linked breakdowns in Theorem 1 and Claim 1:
  1. In the buffer threshold `B \geq A \log A` (line 349), `A := 32 p_1 \tau_M (\zeta^2 + 16\bar{L}^2) / (3\mu^2) < 0`,
     so `\log A` is undefined over `\mathbb{R}` (and line 856,
     `\log B / B \leq 3\mu^2 / (16 p_1 \tau_M (\zeta^2 + 16\bar{L}^2)) < 0`, fails for all `B \geq 2`).
  2. When `\alpha_k < -1`, the denominator `8(\alpha_k + 1)(\zeta^2 + 16\bar{L}^2)` is negative, so
     Claim 1 (line 701) fails since `\eta_k > 0`.
  3. Even with a positive rate constant or when `\alpha_k < -1`, the stochastic-error factor
     `(\alpha_k + 1)` in Eq. (22) (line 360) is negative, which drives the entire
     right-hand side of Eq. (22) strictly below `0 \leq \mathbb{E}\|x_{T_k + 1}^{(k)} - x^*\|^2`.
- **Compiling counterexample**:
  `Papers.arxiv_2601_01502.erratum_small_mixing_neg_tauM_counterexample`
  (`Papers/arxiv_2601_01502/MainConvergenceRegimeErrata.lean`): on `X = \mathbb{R}` with
  `F(x) = x`, `\widetilde{F}(x, z) = x + z / 6` under i.i.d. Rademacher noise `z_n \in \{-1, 1\}`,
  `x^* = 0`, `x_1 = 0`, `D = 1`, `L = \widetilde{L}_1 = \mu = 1` (`\bar{L} = 2`), `\sigma = 1/4`,
  `\zeta = 0`, `C_M = (20/9) \cdot 2^{-20} > 0`, `C_B = 1023 / (18 \cdot 2^{20}) > 0`, and
  `\rho_1 = \rho_2 = 1/2`, we have `C = 2^{-10} / 18 \in (0, \mu / 18)`, `\tau_M = -10 < 0`,
  `Q_0 = 8M / 9 > 1`, and at `B = 4`, `k = 1` (`T_1 = 2`, `\tau_1 = 2`, `\alpha_1 = -5 < -1`),
  every standing assumption (Assumptions 1–5 with strictly positive `C_M, C_B > 0`, `\mu \leq \bar{L}`,
  `1 \leq Q_0`, `A \cdot \mathrm{log}(A) \leq B`) holds, yet Claim 1 fails
  (`\eta_1 = 3 / 1024 > -3 / 2048`) and the literal right-hand side of Eq. (22) is
  strictly negative (`< -1 < 0 \leq \mathbb{E}\|x_{T_1 + 1}^{(1)} - x^*\|^2`).
- **Amended statements**: `recursion_proposition_schedule`, `recursion_proposition`,
  `thm_main_error_schedule`, `thm_main_error`, `thm_main_error_dynamic`, `corollary_GLM_1`, and
  `corollary_RL_1` state the explicit mixing-constant condition `C = 0 ∨ μ ≤ 18 * C` (so that
  `\tau_M \geq 0` whenever `C > 0`, while the exact `C = 0` i.i.d./unbiased limit sets `\tau_M := 0`;
  noting that when `0 < C < \mu / 18`, any positive constants `C_M' \geq C_M, C_B' \geq C_B`
  giving `C' \geq \mu / 18` still satisfy Assumptions 4–5).

---

### 9. Exponential Weight (`259/256`) and Tightened Young Constants in Proposition 1

- **Source location**: `arXiv:2601.01502`, `main-paper-template.tex`, Sections 7.2–7.3
  (Proposition 1 and the proof of Theorem 1).
- **Note**: Two internal proof steps in Proposition 1 and Theorem 1 require tightened constants:
  1. **Exponential weight factor `259/256` (`merExpWeight`)**: In Section 7.2, Proposition 1 defines
     `\Gamma_t := (1 + \mu \eta_k)^t`, and the proof of Theorem 1 subsequently invokes the bound
     `(1 + p_k \log T_k / T_k)^{-T_k} \leq T_k^{-p_k}`, which fails because `(1 + x / T)^{-T} > e^{-x}`
     for all `x > 0` and `T \geq 1`. Replacing `\Gamma_t` with
     `merExpWeight` `(1 + (259/256) \mu \eta_k)^t` repairs this step while remaining compatible with
     the telescoping recursion in Proposition 1.
  2. **Tightened Young constants (`merCoeffG`)**: In Section 7.3, verifying the telescoping condition
     `A_t \geq G_{t+1}` drops a factor of `2` in the Young's inequality cross-terms. Using tightened
     Young constants in `merCoeffG` (via `claim_inner_prod_tight` and `one_step_pointwise_bound`)
     restores `A_t \geq G_{t+1}` (`merCoeffG_succ_le_merCoeffA`) and preserves the resulting bound
     for Theorem 1.
- **Formalized statement**: `recursion_proposition` and `recursion_proposition_schedule` (in
  `Papers/arxiv_2601_01502/Recursion.lean` and `Papers/arxiv_2601_01502/Convergence.lean`) use
  `merExpWeight` with factor `259/256` and the tightened `merCoeffG` constants, yielding
  `merCoeffG_succ_le_merCoeffA` and the amended Theorem 1 bounds in `thm_main_error`.

## Source & Attribution

- **Title**: *Multiscale replay: A robust algorithm for stochastic variational inequalities with a Markovian buffer*
- **Author(s)**: Milind Nakul, Tianjiao Li, Ashwin Pananjady
- **Copyright**: Copyright © 2026 Milind Nakul, Tianjiao Li, Ashwin Pananjady (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01502 (`arXiv:2601.01502v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical content of `arXiv:2601.01502` inside
`namespace Papers.arxiv_2601_01502`, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external custom axioms or open-conjecture hypotheses.

- **Formalized sections**: Sections 1, 2 (Sections 2.1–2.2), 3, 4 (Sections 4.1–4.3), 5
  (Sections 5.1–5.2), and 7 (Sections 7.1–7.7), covering every definition, algorithm, assumption,
  claim, lemma, proposition, theorem, and corollary in the compiled paper.
- **Non-theorem sections not formalized**: Section 6 (*Numerical results*, simulation setups and
  empirical performance plots) and Section 8 (*Discussion*, informal open-problem remarks).
- **Amended statements**: Several constants and implicit regime conditions in the source paper
  required mathematical adjustments (documented with respectful explanations, exact compiled TeX
  line citations, compiling counterexamples on genuine carriers satisfying all standing assumptions,
  and sharp amended statements in `## Formalization Notes`).

## Mathematical Carriers

- **Variational inequality domain**: Real Hilbert space `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]` (specialized to `EuclideanSpace ℝ (Fin d)` for GLMs and RL policy evaluation), closed convex feasible set `X : Set E`, and metric projection `Metric.nearestPointProj`.
- **Filtered probability spaces and Markov chains**: `(Ω, m₀, P)` with discrete-time filtration `Filtration ℕ m₀`, conditional expectation `MeasureTheory.condExp`, regular conditional distributions `ProbabilityTheory.condDistrib`, stationary Markov chain laws `TauCeti.Probability.markovChainLaw`, and i.i.d. product laws `Measure.pi` / `Measure.infinitePi`.
- **Total variation and optimal transport**: `MeasureTheory.tvDist` (`tvDist μ ν = 2 * d_TV(μ, ν)`) and `1`-Wasserstein extended distance `TauCeti.wassersteinEDist` over Polish metric spaces.
- **Spectral theory of symmetric feature Gram matrices**: `Matrix.IsHermitian.minEigenvalue`, `Matrix.IsHermitian.maxEigenvalue`, `Matrix.PosDef`, and `Matrix.PosSemidef`.

## Section-to-Module Mapping

| Source section / statement (`main-paper-template.tex`) | Module | Principal Lean declarations |
|:--- |:--- |:--- |
| Sec. 1 (Eqs. (1)–(3)) | `Defs.lean` | `IsVISolution`, `IsLipschitzOnSet`, `IsGenStronglyMonotone`, `IsStronglyMonotoneOn`, `strongMonotoneOn_imp_genStronglyMonotone`, `unique_viSolution_of_genStronglyMonotone` |
| Sec. 2.1 (Eqs. (6)–(7)) | `GLM.lean` | `GLMRawSample`, `GLMSample`, `GLMBoundedSample`, `glmOperator`, `glmStochOperator`, `glmBoundedStochOperator`, `glmOperator_isVISolution`, `glmOperator_lipschitz`, `glmOperator_stronglyMonotone`, `glmOperator_genStronglyMonotone` |
| Sec. 2.2 (Eqs. (8)–(10)) | `PolicyEvaluationOperator.lean` | `rlExpectedReward`, `rlBellmanOp`, `rlTrueValue`, `rlTransition_piL2_le`, `rlBellmanOp_piL2_contraction`, `rlFeatureMatrix`, `rlUnweightedGram`, `rlWeightedGram`, `rlOperator`, `rlOperator_eq_matrix`, `rlOperator_lipschitz`, `rlOperator_stronglyMonotone`, `rlFixedPoint`, `rlStochOperator`, `erratum_rl_cov_matrix_counterexample` |
| Sec. 3 (Algorithm 1, Eq. (12)) | `Defs.lean` | `viProjStep`, `isMinOn_merObjective_iff_eq_viProjStep`, `saEpochIterates`, `merIterate`, `merDynamicBufferStep`, `merDynamicIndexStep`, `merDynamic_epoch_index_gap` |
| Sec. 4.1 (Assumptions 1–5, Eqs. (17)–(20)) | `Defs.lean` | `HasBoundedDomainAndInit`, `IsStochasticLipschitz1`, `HasStateDependentNoise`, `HasOptimalBiasDecay`, `HasDiffBiasDecay`, `combinedMixingConst`, `effectiveMixingTime`, `replayGap`, `epochSteps`, `alphaParam`, `combinedLipschitz`, `detPrefactor`, `logExponent`, `merStepSize` |
| Sec. 4.2 (Theorem 1, Eqs. (21)–(22)) | `MainConvergence.lean`, `MainConvergenceErrata.lean`, `MainConvergenceRegimeErrata.lean` | `thm_main_error_schedule`, `thm_main_error`, `thm_main_error_dynamic`, `erratum_mu_le_Lbar_counterexample`, `erratum_main_error_high_noise_counterexample`, `erratum_main_error_det_rate_counterexample`, `erratum_small_mixing_neg_tauM_counterexample` |
| Sec. 4.3 (Assumptions 6–7, Theorem 2, Eqs. (27)–(28)) | `WassersteinTraj.lean`, `EmulationIID.lean` | `IsWassersteinMixing`, `IsStochasticLipschitz2`, `thm_emulate_iid`, `corollary_emulate_iid`, `erratum_emulate_iid_counterexample`, `erratum_emulate_iid_counterexample_eighth` |
| Sec. 5.1 (Assumption 8, Corollaries 1–2) | `GLM.lean` | `HasTVMixing`, `hasDiffBiasDecay_of_hasTVMixing`, `hasTVMixing_markovChainLaw`, `corollary_GLM_1`, `corollary_GLM_2`, `erratum_glm_2_sqrt2_counterexample`, `erratum_glm_2_diam_counterexample` |
| Sec. 5.2 (Corollaries 3–4) | `PolicyEvaluation.lean` | `HasRLSampleTVMixing`, `corollary_RL_1`, `thm_RL_emulate_iid`, `corollary_RL_2` |
| Sec. 7.1 (Lemmas 1–2) | `ProbTools.lean` | `mixing_norm_bound`, `mixing_inner_prod_bound`, `bias_variance_bound_meas_of_lipschitz`, `norm_integral_sub_integral_le_mul_tvDist` |
| Sec. 7.2 (Claim 1, proof of Theorem 1) | `MainConvergence.lean`, `MainConvergenceErrata.lean`, `MainConvergenceRegimeErrata.lean` | `merCoeffG_one_le`, `claim_eta`, `thm_main_error`, `erratum_claim_eta_nonmonotone_counterexample`, `erratum_small_mixing_neg_tauM_counterexample` |
| Sec. 7.3 (Proposition 1, Lemma 3, Claim 2) | `Defs.lean`, `Convergence.lean`, `Recursion.lean` | `three_point_MER`, `contraction_lemma`, `claim_inner_prod`, `one_step_pointwise_bound`, `merCoeffG_succ_le_merCoeffA`, `recursion_proposition_schedule`, `recursion_proposition` |
| Sec. 7.4 (Lemma 4, proof of Theorem 2) | `Defs.lean`, `WassersteinTraj.lean`, `EmulationIID.lean` | `sserIterate`, `sser_trajectory_lipschitz`, `wasserstein_markov_traj_bound_stationary`, `wasserstein_bound` |
| Sec. 7.5–7.6 (proofs of Corollaries 1–2) | `GLM.lean` | `glmStochOperator_lipschitz1`, `glm_hasStateDependentNoise`, `glm_hasStateDependentNoise_of_indep`, `glm_hasOptimalBiasDecay`, `glm_lipschitz2` |
| Sec. 7.7 (Lemmas 5–6, proofs of Corollaries 3–4) | `PolicyEvaluationOperator.lean`, `PolicyEvaluation.lean` | `rlStochOperator_lipschitz1`, `rl_hasStateDependentNoise`, `rl_hasOptimalBiasDecay_of_tvMixing`, `rl_hasDiffBiasDecay_of_tvMixing`, `lemma_theta_bound`, `lemma_RL_lipschitz2`, `erratum_rl_lipschitz2_counterexample` |
