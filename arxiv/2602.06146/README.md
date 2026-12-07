# Optimistic Training and Convergence of Q-Learning -- Extended Version (`arXiv:2602.06146v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified mathematical and numerical discrepancies observed when formalizing
Prashant Mehta and Sean Meyn, *Optimistic Training and Convergence of Q-Learning -- Extended
Version* (`arXiv:2602.06146v1`).
Each entry cites the exact location in `arXiv:2602.06146v1`, provides a compiling Lean 4
counterexample or exact verification under the paper's standing assumptions, and points to the
amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Reversed Sign Conditions in Cases 2 and 3 of Proposition 2.2

- **Source location**: `arXiv:2602.06146v1`, Section 2.2, Proposition 2.2.
- **Note**:
  Under the standing assumptions of Lemma 2.1, the piecewise-linear representation gives
  $\bar{f}(\theta) = A(\theta)\theta - b$ with $b = -\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$, so
  $\bar{f}(0) = +\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$ and
  $\bar{f}(\theta) = (-R + \gamma R_{1,\oplus})\theta + \beta$ for $\theta \ge 0$,
  $\bar{f}(\theta) = (-R + \gamma R_{1,\ominus})\theta + \beta$ for $\theta < 0$, where
  $\beta = \mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$ and $-R + \gamma R_{1,\oplus} < 0$.
  When $\gamma R_{1,\ominus} > R$ (so the slope for $\theta < 0$ is strictly positive while the
  slope for $\theta \ge 0$ is strictly negative):
  - **Two roots** $\theta^{*-} < 0 < \theta^{*+}$ occur when $\beta = \mathbb{E}_\varpi[\psi(Z_k) c(Z_k)] > 0$
    (rather than $< 0$ as printed in Case 2 of Proposition 2.2);
  - **No root** occurs when $\beta = \mathbb{E}_\varpi[\psi(Z_k) c(Z_k)] < 0$
    (rather than $> 0$ as printed in Case 3 of Proposition 2.2).

  This sign reversal matches the schematic plots in Section 2.2 (where $b = -\mathbb{E}_\varpi[\psi c] < 0$
  yields zeros $\theta^{*-} < 0 < \theta^{*+}$, and the three-panel figure depicts Cases 1–3).
- **Compiling counterexamples (`Papers/arxiv_2602_06146/Oblivious.lean`)**:
  Using the genuine real-state Markov kernel `obliviousErratumKernel` with unique invariant
  probability measure $\varpi_{\mathrm{err}} = \mathcal{N}(0, 1) \otimes \mathrm{Unif}(\{0, 1\})$,
  bounded continuous nonnegative basis $\psi_{\mathrm{err}}(x, 0) = 1$,
  $\psi_{\mathrm{err}}(x, 1) = 3$, and discount $\gamma = 9/10$:
  - `erratum_Qprobs_oblivious_case2_counterexample` (constant cost $c \equiv -1$): satisfies
    $R = 5 < 27/5 = \gamma R_{1,\ominus}$ and $\mathbb{E}_{\varpi_{\mathrm{err}}}[\psi c] = -2 < 0$,
    yet $\bar{f}(\theta) \neq 0$ for every $\theta \in \mathbb{R}$.
  - `erratum_Qprobs_oblivious_case3_counterexample` (constant cost $c \equiv 1$): satisfies
    $R = 5 < 27/5 = \gamma R_{1,\ominus}$ and $\mathbb{E}_{\varpi_{\mathrm{err}}}[\psi c] = 2 > 0$,
    yet $\bar{f}$ has two distinct roots $\theta_1 < 0 < \theta_2$.
- **Amended theorems (`Papers/arxiv_2602_06146/Oblivious.lean`)**:
  - `prop_Qprobs_oblivious_case2_repaired`: under $R < \gamma R_{1,\ominus}$ and
    $\mathbb{E}_\varpi[\psi c] > 0$, proves the exact root set $\{\theta^{*-}, \theta^{*+}\}$ with
    $\theta^{*-} < 0 < \theta^{*+}$ and divergence to $-\infty$ for initial condition
    $\vartheta_0 < \theta^{*-}$.
  - `prop_Qprobs_oblivious_case3_repaired`: under $R < \gamma R_{1,\ominus}$ and
    $\mathbb{E}_\varpi[\psi c] < 0$, proves nonexistence of any root.

---

### 2. MSBE Gradient Sign (Eq. (7)) and Nonexistence of Smooth Stationary Points at Greedy Kinks (Proposition 2.5 Part (ii))

- **Source location**: `arXiv:2602.06146v1`, Section 1 (immediately following Eq. (7)) and
  Section 2.5, Proposition 2.5 Part (ii).
- **Discrepancies**:
  1. **Gradient sign**: Section 1 states $\bar{f}(\theta) = \frac{1}{2} \nabla \Gamma(\theta)$ on
     differentiability points of the oblivious MSBE objective $\Gamma(\theta)$ in
     Eq. (7). With the temporal-difference residual
     $e^\theta(x, u) = -Q^\theta(x, u) + c(x, u) + \gamma \sum_{x'} P(x, u, x') \underline{Q}^\theta(x')$
     and eligibility vector $\zeta^\theta(x, u) = \psi(x, u) - \gamma \sum_{x'} P(x, u, x') \psi(x', \phi^\theta(x'))$,
     we have $\nabla e^\theta(x, u) = -\zeta^\theta(x, u)$ on $\mathcal{C}^\Theta$, so the exact
     relation is $\nabla \Gamma_\varpi(\theta) = -2 \bar{f}_{\mathrm{MSBE}}(\theta)$, i.e.,
     $\bar{f}_{\mathrm{MSBE}}(\theta) = -\frac{1}{2} \nabla \Gamma_\varpi(\theta)$ (making
     MSBE-SGD a descent flow for $\Gamma$).
  2. **Nonsmooth kinks in Part (ii)**: Proposition 2.5 Part (ii) asserts existence of a
     solution $\theta^*$ to $\nabla \Gamma(\theta^*) = 0$ under the assumptions of Proposition
     2.3. Because $\underline{Q}^\theta(x') = \min_u Q^\theta(x', u)$ is piecewise linear
     with kinks whenever greedy ties occur ($\theta \notin \mathcal{C}^\Theta$), the unique global
     minimizer of $\Gamma$ (or of $\Gamma$ under the tamed Gibbs policy) can occur at a kink where
     $\Gamma$ is not differentiable and no zero of $\bar{f}_{\mathrm{MSBE}}$ exists under any greedy
     tie-breaking selector.
- **Compiling verification & counterexample (`Papers/arxiv_2602_06146/MSBEStationary.lean`)**:
  - `hasFDerivAt_msbeLoss_oblivious`: proves `HasFDerivAt (msbeLoss P c γ ψ ϖ) (-(2 : ℝ) • innerSL ℝ (msbeMeanFlow P c γ ψ ϖ φ θ)) θ` for $\theta \in \mathcal{C}^\Theta$.
  - `erratum_QSGDtamed_part_ii_counterexample`: exhibits the two-state, two-action,
    one-dimensional MDP (`msbeCounterP ≡ 1/2`, `msbeCounterNu ≡ 1/2`, $\gamma = 1/4$,
    $\psi(0, \cdot) = 0$, $\psi(1, 0) = -1$, $\psi(1, 1) = 1$, $c(0, \cdot) = -4$,
    $c(1, \cdot) = 0$), proves that it satisfies `IsMDPTransitionKernel`, `IsProbDist`,
    `IsAperiodicUnichain`, and `PosDef` autocorrelation `R_W`, and proves that for every
    $\varepsilon \in (0, 1)$ and every $\kappa > 0$:
    - `tamedMsbeLoss` has **no** $\theta \in \mathbb{R}^1$ with `HasFDerivAt (tamedMsbeLoss ...) 0 θ`, and
    - `tamedMsbeMeanFlow` has **no** zero $\theta \in \mathbb{R}^1$ under any greedy selector `φRule`.
- **Amended theorems (`Papers/arxiv_2602_06146/MSBEStationary.lean` & `StochasticStability.lean`)**:
  - `prop_QSGDtamed_exists_globalMin`: `tamedMsbeLoss` always attains a global minimum $\theta^*$,
    which satisfies `HasFDerivAt (tamedMsbeLoss ...) 0 θ*` whenever $\theta^* \in \mathcal{C}^\Theta$.
  - `prop_QSGDtamed_exists_filippov_zero`: the Filippov/Clarke set-valued MSBE mean flow
    `msbeFilippovSet` always admits an equilibrium $0 \in \mathrm{msbeFilippovSet}(\theta^*)$.
  - Combined in `prop_QSGDtamed` (`StochasticStability.lean`).

---

### 3. Leading-Digit Typo in $Q^\blacklozenge(0, 0)$ in Section 3.2

- **Source location**: `arXiv:2602.06146v1`, Section 3.2, displayed $2 \times 2$ matrix for
  $Q^\blacklozenge$.
- **Note**:
  Using the four-decimal transition matrices $P_0, P_1$, cost matrices $c, c_g$, and discount
  $\gamma = 0.75$ given in Section 3.2, the displayed matrix prints
  $Q^\blacklozenge(0, 0) = 3.5603$. Solving the exact Bellman optimality equation
  $Q^\blacklozenge = c_g + \gamma P \underline{Q}^\blacklozenge$ gives the exact rational values
  (`exampleQgExact`):
  $$Q^\blacklozenge(0, 0) = \frac{175890583}{26811250} \approx 6.5603276\dots$$
  with the other three entries $Q^\blacklozenge(0, 1) \approx 8.5661054$,
  $Q^\blacklozenge(1, 0) \approx 5.4102503$, and $Q^\blacklozenge(1, 1) \approx 3.6770223$ and
  greedy policy $\phi^\blacklozenge(x) = x$ all matching the paper. Thus `3.5603` is a
  leading-digit typo for `6.5603`.
- **Compiling verification (`Papers/arxiv_2602_06146/TwoPBEExample.lean`)**:
  - `mdpOptimalQValue_exampleCg_eq` proves that `mdpOptimalQValue exampleP exampleCg exampleGamma`
    equals `exampleQgExact` identically.
  - `erratum_twoPBE_example_Qg_entry` verifies
    $6.5603 < Q^\blacklozenge(0, 0) < 6.5604$ and $Q^\blacklozenge(0, 0) \neq 3.5603$.

## Source & Attribution

- **Title**: *Optimistic Training and Convergence of Q-Learning -- Extended Version*
- **Author(s)**: Prashant Mehta, Sean Meyn
- **Copyright**: Copyright © 2026 Prashant Mehta, Sean Meyn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06146 (`arXiv:2602.06146v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Scope

This directory formalizes the mathematical definitions, lemmas, propositions, and examples of
Prashant Mehta and Sean Meyn, *Optimistic Training and Convergence of Q-Learning -- Extended
Version* (`arXiv:2602.06146v1`),
entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero external axioms.

### Scope Notes

- **Verified source discrepancies**: Three statement/typographical discrepancies in
  `arXiv:2602.06146v1` were identified during formalization, proved via compiling counterexamples or
  exact rational computations, and paired with sharp amended theorems in
  `## Formalization Notes`:
  1. Reversed sign conditions on $\mathbb{E}_\varpi[\psi(Z_k) c(Z_k)]$ in Cases 2 and 3 of
     Proposition 2.2.
  2. Missing minus sign in the Section 1 MSBE gradient formula $\bar{f}_{\mathrm{MSBE}} = -\frac{1}{2}\nabla \Gamma$
     and nonexistence of smooth stationary points / classical MSBE zeros at greedy tie-breaking kinks
     in Proposition 2.5 Part (ii) (repaired via global minimum attainment and Filippov
     generalized equilibria).
  3. Leading-digit typo $Q^\blacklozenge(0, 0) = 3.5603$ for $6.5603276\dots$ in Section 3.2.
- **Stochastic process assumptions & realization**: Stochastic approximation stability
  (`prop_Qtamed`, `prop_QSGDtamed`) and 1D sample-path convergence (`prop_ben99`) hold under the
  standard Robbins–Monro schedule `ProbabilityTheory.IsRobbinsMonroStepSize α` (requiring no
  bounded step-size variation $\sum_n |\alpha_{n+1} - \alpha_n| < \infty$, no strict positivity
  assumption $\alpha_n > 0$, and no initial-iterate integrability). `PathSpaceRealization.lean`
  constructs the canonical Ionescu–Tulcea trajectory measure realizing `IsTamedQLearningProcess` on
  `MeasureTheory.Filtration.piLE` and instantiates a concrete two-state witness.
- **Section 2.2 continuous-state example & empirical simulation figures**: `Oblivious.lean`
  formalizes the full 1D continuous-state binary-action oblivious theory (Lemma 2.1,
  Proposition 2.2), the invariant Gaussian AR(1) state-action kernel and
  integrability of Section 2.2, and explicit closed-form real-state counterexamples. Numerical
  plots and Monte-Carlo trajectory/histogram experiments (Figure 1 and the simulation figures in
  Sections 2.2, 3.2, and 3.3) are empirical illustrations rather than mathematical theorems;
  meanwhile, the unstated MSBE-SGD analog in Section 3.3 and the $\varepsilon$-greedy extension in
  Section 3.1 are both formally proved and instantiated on the Section 3.2 two-state MDP in
  `TwoPBEExample.lean`.
- **Policy continuity region (Eq. (20))**: In the Section 1 notation summary,
  `arXiv:2602.06146v1` prints $\phi^\star(x)$ instead of $\phi^\theta(x)$ inside the definition of
  $\mathcal{C}^\Theta$; `Defs.lean` defines `policyContinuityRegion` faithfully using the
  parameter-dependent greedy policy $\phi^\theta$ as described in the surrounding text.

---

## Module Architecture

| Module | Contents & Key Declarations |
|:--- |:--- |
| [`../arxiv_2602_06146.lean`](Papers/arxiv_2602_06146/) | Top-level umbrella importing all 16 modules |
| [`Defs.lean`](Papers/arxiv_2602_06146/Defs.lean) | Linear $Q$-classes, greedy policies, `policyContinuityRegion`, `tamedGibbsPolicy`, `tamedPbeMeanFlow`, `tamedMsbeMeanFlow`, `tamedMsbeLoss`, `IsTamedQLearningProcess` |
| [`Oblivious.lean`](Papers/arxiv_2602_06146/Oblivious.lean) | Lemma 2.1, `prop_Qprobs_oblivious_case1`, amended Cases 2 & 3 of Proposition 2.2, Section 2.2 Gaussian AR(1) kernel invariance, Note 1 counterexamples |
| [`Doeblin.lean`](Papers/arxiv_2602_06146/Doeblin.lean) | Dobrushin oscillation contraction rate, deviation matrices `tamedDeviationMatrix`, uniform resolvent & deviation bounds |
| [`TamingRegularity.lean`](Papers/arxiv_2602_06146/TamingRegularity.lean) | Fréchet derivative of $\kappa_\theta Q^\theta$, $O(1 / (1 + \|\theta\|))$ Lipschitz decay of `tamedJointStationary` and `tamedDeviationMatrix`, global continuity |
| [`Stability.lean`](Papers/arxiv_2602_06146/Stability.lean) | Gibbs gap bound, Brouwer fixed-point root existence (`prop_Qtamed_exists_root`), deterministic quadratic drift (`prop_Qtamed_quadLyap`, `prop_QSGDtamed_quadLyap`), MSBE coercivity (`prop_QSGDtamed_loss_coercive`) |
| [`MSBEStationary.lean`](Papers/arxiv_2602_06146/MSBEStationary.lean) | MSBE gradient identity `hasFDerivAt_msbeLoss_oblivious`, Note 2 counterexample `erratum_QSGDtamed_part_ii_counterexample`, `prop_QSGDtamed_exists_globalMin`, `prop_QSGDtamed_exists_filippov_zero` |
| [`StochasticStabilityCore.lean`](Papers/arxiv_2602_06146/StochasticStabilityCore.lean) | Bounded-increment log Lyapunov function `logLyap`, normalized drift bounds, uniform finite-lag Doeblin mixing `doeblin_tamedJointMatrix_lag_bound` |
| [`StochasticStability.lean`](Papers/arxiv_2602_06146/StochasticStability.lean) | Sample-path a.s. ultimate boundedness (`prop_Qtamed_ubq`, `prop_QSGDtamed_ubq`) and combined `prop_Qtamed`, `prop_QSGDtamed` |
| [`OneDimAnalytic.lean`](Papers/arxiv_2602_06146/OneDimAnalytic.lean) | 1D analytic extensions `tamedPbeMeanFlow1DPlus`/`Minus`, semianalyticity `isSemianalytic_setOf_tamedPbeMeanFlow_sq_ge`, `prop_ben99_finite_roots` |
| [`OneDimConvergenceCore.lean`](Papers/arxiv_2602_06146/OneDimConvergenceCore.lean) | Clamped 1D semiflow via `ODE.boundedLipschitzFlow`, Benaïm–Lyapunov–connectedness theorem `tendsto_of_ben99_1d_perturbed_ode`, `Nat.nth` zero-step compression |
| [`OneDimConvergence.lean`](Papers/arxiv_2602_06146/OneDimConvergence.lean) | `ae_isKushnerClarkNoise_tamedQLearning_oneDim` and Proposition 2.4 (`prop_ben99`) |
| [`TwoBasisHurwitz.lean`](Papers/arxiv_2602_06146/TwoBasisHurwitz.lean) | Two-dimensional ideal basis `twoBasis`, Hurwitz criteria, on-policy PBE/MSBE Jacobians, Banach root finder, `IsLocallyExpStableEq` |
| [`TwoPBESmoothness.lean`](Papers/arxiv_2602_06146/TwoPBESmoothness.lean) | Exponential concentration and uniform $O(\kappa e^{-c_1 \kappa})$ derivative/perturbation bounds for tamed Gibbs mean flows on strict-gap balls |
| [`TwoPBE.lean`](Papers/arxiv_2602_06146/TwoPBE.lean) | Proposition 3.1 (`prop_twoPBE`), $\varepsilon$-greedy analog (`prop_twoPBE_epsGreedy`), MSBE-SGD analog (`prop_twoPBE_msbe`) |
| [`TwoPBEExample.lean`](Papers/arxiv_2602_06146/TwoPBEExample.lean) | Exact rational Section 3.2 two-state MDP, joint satisfiability witnesses (`twoPBE_example_witness`, `twoPBE_epsGreedy_example_witness`, `twoPBE_msbe_example_witness`), and `erratum_twoPBE_example_Qg_entry` |
| [`PathSpaceRealization.lean`](Papers/arxiv_2602_06146/PathSpaceRealization.lean) | Canonical Ionescu–Tulcea realization `isTamedQLearningProcess_trajMeasure` and non-vacuous `Fin 2` witness `witness_isTamedQLearningProcess` |

---

## Source-to-Lean Result Mapping

| Paper Item (`arXiv:2602.06146v1`) | Lean Declaration(s) |
|:--- |:--- |
| Eqs. (2)–(8), (14) (Bellman equation, Q-learning, tamed Gibbs policy) | `Papers.arxiv_2602_06146.tamedGibbsPolicy`, `tamedPbeMeanFlow`, `tamedMsbeLoss`, `IsTamedQLearningProcess` |
| Eq. (7) MSBE gradient relation (corrected sign) | `hasFDerivAt_msbeLoss_oblivious` (`MSBEStationary.lean`) |
| Lemma 2.1 (differentiability, piecewise-linear form, concavity) | `hasFDerivAt_pbeMeanFlow_of_mem_policyContinuityRegion`, `pbeMeanFlow_eq_jacobian_sub_bias`, `concaveOn_pbeMeanFlow_coord` (`Oblivious.lean`) |
| Proposition 2.2 (Case 1, repaired Cases 2–3, Section 2.2 AR(1) example) | `prop_Qprobs_oblivious_case1`, `prop_Qprobs_oblivious_case2_repaired`, `prop_Qprobs_oblivious_case3_repaired`, `invariant_ar1ObliviousKernel` (`Oblivious.lean`) |
| Proposition 2.3 (quadratic Lyapunov drift, Eq. (15) ultimate boundedness, PBE root) | `prop_Qtamed_quadLyap`, `prop_Qtamed_exists_root`, `prop_Qtamed_ubq`, `prop_Qtamed` (`Stability.lean`, `StochasticStability.lean`) |
| Proposition 2.4 (1D finite roots & a.s. sample-path convergence) | `prop_ben99_finite_roots`, `isSemianalytic_setOf_tamedPbeMeanFlow_sq_ge`, `prop_ben99` (`OneDimAnalytic.lean`, `OneDimConvergence.lean`) |
| Proposition 2.5 (uniform stability + repaired Part (ii)) | `prop_QSGDtamed_quadLyap`, `prop_QSGDtamed_ubq`, `prop_QSGDtamed_exists_globalMin`, `prop_QSGDtamed_exists_filippov_zero`, `prop_QSGDtamed` (`Stability.lean`, `MSBEStationary.lean`, `StochasticStability.lean`) |
| Proposition 3.1 (2D multiple Hurwitz & EAS equilibria) | `prop_twoPBE`, `prop_twoPBE_epsGreedy`, `prop_twoPBE_msbe` (`TwoPBE.lean`) |
| Section 3.2 numerical two-state MDP & Note 3 | `mdpOptimalQValue_exampleC_eq`, `mdpOptimalQValue_exampleCg_eq`, `twoPBE_example_witness`, `twoPBE_epsGreedy_example_witness`, `twoPBE_msbe_example_witness`, `erratum_twoPBE_example_Qg_entry` (`TwoPBEExample.lean`) |

---

## Verification

On a frozen `HEAD` commit, the formalization passes scoped `lake build`, `lake exe runLinter --no-build`,
`lake exe module-system`, `lake exe axioms --module`, and all static/style checks under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2602_06146
lake exe axioms --module Papers.arxiv_2602_06146
```
