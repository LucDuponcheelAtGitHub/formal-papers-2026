# A Minimal Dynamical Model for Incubation–Outbreak Transitions in Social Norm Diffusion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *A Minimal Dynamical Model for Incubation–Outbreak Transitions in Social Norm Diffusion* (`arXiv:2607.25586v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

The notes below record three boundary-condition discrepancies identified between the compiled LaTeX source (`draft_R2.tex`, `arXiv:2607.25586v1`) and the corresponding exact mathematical statements, together with compiling Lean 4 counterexamples and amended theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Critical-Point and Derivative Regime for $g_\varepsilon$ when $\beta < 1$

- **Source location**: `draft_R2.tex` (`arXiv:2607.25586v1`), Section 4, Lemma 4.1(iii) (`\label{lemma:g}`, lines 293–306).
- **Note**:
  1. The first claim states that for *every* $\varepsilon \ge 0$ such that $g_\varepsilon$ is convex, $g_\varepsilon$ admits a unique stationary point $(\hat x_\varepsilon, \hat y_\varepsilon)$ in $A$. When $\beta < 1$, Lemma 4.1(ii) shows that $g_\varepsilon$ is convex on $[0, 1]$ for all $0 \le \varepsilon \le \varepsilon_\beta$, where $\varepsilon_\beta = \frac{(1 - \gamma/\beta)^{1 - \beta}}{1 - \beta} > 0$. At the boundary value $\varepsilon = \varepsilon_\beta$, $C_{\varepsilon_\beta, \beta} = 0$ and
     $$g_{\varepsilon_\beta}(x) = 1 - \frac{\gamma}{\beta} + \frac{\beta}{1 - \beta}(1 - x)$$
     is affine with constant derivative $g'_{\varepsilon_\beta}(x) = -\frac{\beta}{1 - \beta} < 0$ everywhere on $[0, 1]$. Consequently, $g_{\varepsilon_\beta}$ has no stationary point ($g'_{\varepsilon_\beta}(x) = 0$ has no solution); instead, $(\hat x_{\varepsilon_\beta}, \hat y_{\varepsilon_\beta}) = (1, 1 - \gamma/\beta) \in A$ is the unique global minimizer of $g_{\varepsilon_\beta}$ on $[0, 1]$ (an endpoint minimum).
  2. The second claim states that $\frac{\partial \hat x_\varepsilon}{\partial \varepsilon} = \frac{\partial \hat y_\varepsilon}{\partial \varepsilon} > 0$ for *every* $\varepsilon \ge 0$. When $\beta < 1$ and $\varepsilon \ge \varepsilon_\beta$, we have $(1 - \beta) C_{\varepsilon, \beta} = (1 - \beta)(\varepsilon_\beta - \varepsilon) \le 0$. At $\varepsilon = \varepsilon_\beta$ the derivative vanishes, and for $\varepsilon > \varepsilon_\beta$ the base $(1 - \beta)C_{\varepsilon, \beta}$ is negative (so the real fractional power is undefined for general $\beta < 1$, and even when $\frac{1}{1 - \beta} = 2 \in \mathbb{N}$ at $\beta = 1/2$, $\hat x_\varepsilon = 1 - \frac{1}{4}(\varepsilon - \varepsilon_{1/2})^2$ has derivative $-\frac{1}{2}(\varepsilon - \varepsilon_{1/2}) < 0$). As noted in Appendix A of `draft_R2.tex` (line 636), both the interior stationary-point property and strict positivity of the derivative hold on the strict-convexity regime ($\varepsilon \ge 0$ when $\beta \ge 1$, and $0 \le \varepsilon < \varepsilon_\beta$ when $\beta < 1$).
- **Lean counterexamples and repaired declarations**:
  - Counterexamples: `not_exists_hasDerivAt_zero_at_threshold` and `exists_convex_levelCurve_no_stationary` in `Papers/arxiv_2607_25586/LevelSets.lean`; `erratum_critX_deriv_counterexample` in `Papers/arxiv_2607_25586/Transient/Witnesses.lean` (for $\beta = 1/2 > \gamma = 1/4 > 0$, showing zero derivative at $\varepsilon = \varepsilon_\beta$ and negative derivative at $\varepsilon = 2 > \varepsilon_\beta$).
  - Amended theorems in `Papers/arxiv_2607_25586/LevelSets.lean`: `unique_stationary_levelCurve` and `hasDerivAt_critX_pos` on `IsStrictConvexRegime β γ ε`, together with `isStrictMinOn_levelCurve_critX`, `isStrictMinOn_levelCurve_at_threshold`, and `strictMonoOn_critX` on `IsConvexRegime β γ ε`.

### 2. Threshold Boundary Case $\beta = \gamma < 1$ for Subcritical Convergence

- **Source location**: `draft_R2.tex` (`arXiv:2607.25586v1`), Section 5.1, Proposition, item (i) (lines 329–341).
- **Note**:
  When $\beta \le \gamma$ and $x_0 < 1$, the proposition asserts that $(x(t), y(t)) \to (x^*, 0)$ where $(x^*, 0) \in A$ is the unique point satisfying $H_\beta(x_0, y_0) = H_\beta(x^*, 0)$. When $\beta = \gamma < 1$, however,
  $$H_\beta(x, 0) = -\frac{\beta}{1 - \beta}(1 - x)^{1 - \beta} < 0 \qquad \forall x \in [0, 1),$$
  while $H_\beta(1, 0)$ is undefined (as noted in Remark `\ref{remark:H}`). For any initial condition $(x_0, y_0) \in A$ with $x_0 < 1$ and $y_0 \ge \frac{\beta}{1 - \beta}(1 - x_0)$, we have
  $$H_\beta(x_0, y_0) = y_0(1 - x_0)^{-\beta} - \frac{\beta}{1 - \beta}(1 - x_0)^{1 - \beta} \ge 0.$$
  Hence no $x^* \in [0, 1)$ satisfies $H_\beta(x^*, 0) = H_\beta(x_0, y_0)$, and the trajectory instead converges to $(1, 0)$ (where even $\lim_{x \to 1^-} H_\beta(x, 0) = 0 \neq H_\beta(x_0, y_0)$ whenever $H_\beta(x_0, y_0) > 0$). When $\beta < \gamma$, or $\beta = \gamma \ge 1$, or ($\beta = \gamma < 1$ and $H_\beta(x_0, y_0) < 0$), the unique $x^* \in [0, 1)$ exists and $(x(t), y(t)) \to (x^*, 0)$.
- **Lean counterexample and repaired declarations**:
  - Counterexample: `erratum_below_threshold_counterexample` in `Papers/arxiv_2607_25586/Transient/Witnesses.lean` (for $\beta = \gamma = 1/2$ and $(x_0, y_0) = (3/4, 3/4) \in A$, where $x_0 < 1$ and $H_{1/2}(3/4, 3/4) = 1 > 0$, proving no $x^* \in [0, 1)$ satisfies $H_{1/2}(x^*, 0) = H_{1/2}(3/4, 3/4)$ and that the trajectory converges to $(1, 0)$).
  - Amended theorems in `Papers/arxiv_2607_25586/Asymptotics.lean`: `tendsto_below_threshold_unique` (covering $\beta < \gamma \vee 1 \le \beta \vee H_\beta(x_0, y_0) < 0$) and `tendsto_at_threshold_lt_one_ge_zero` (covering $\beta = \gamma < 1$ with $H_\beta(x_0, y_0) \ge 0$).

### 3. Right-Boundary Segment $\{1\} \times [1 - \gamma/\beta, 1]$ in $\bar{A}$ when $\beta \ge 1$

- **Source location**: `draft_R2.tex` (`arXiv:2607.25586v1`), Section 5.2, Definition at lines 499–512 and Proposition 5.4(iii) (`\label{prop:y_der}`, lines 537–544).
- **Note**:
  When $\beta > \gamma$ and $\beta \ge 1$, the definition sets $A_- = \emptyset$ and $\bar{A} = A \setminus (A_s \cup A_+ \cup A_-)$. Consequently, every point $(1, y_0)$ on the right boundary with $y^* = 1 - \gamma/\beta \le y_0 \le 1$ belongs to $\bar{A}$. For $(1, y^*)$, the trajectory is stationary ($y(t) \equiv y^*$). For $y^* < y_0 \le 1$, we have $x(t) \equiv 1$ and $\dot y(t) = \beta(y^* - y(t))y(t) < 0$ for all $t \ge 0$, so $y(t)$ is strictly decreasing on all of $[0, \infty)$ and converges asymptotically to $y^*$ without attaining a finite-time minimum or entering an increasing phase. Restricting the two-phase U-shaped characterization to $(x_0, y_0) \in \bar{A}$ with $x_0 < 1$ (or placing $\{1\} \times [y^*, 1]$ into $A_-$ when $\beta \ge 1$, matching $\lim_{\beta \to 1^-} g_{\varepsilon_\beta}(1) = y^*$) yields an exact dichotomy.
- **Lean counterexample and repaired declarations**:
  - Counterexample: `erratum_regionABar_boundary_counterexample` in `Papers/arxiv_2607_25586/Transient/Witnesses.lean` (for $\beta = 1$, $\gamma = 1/2$, and $(x_0, y_0) = (1, 3/4) \in \bar{A}$, proving $y(t)$ is strictly decreasing on $[0, \infty)$, converges to $1/2$, and attains no finite-time minimum).
  - Amended theorems in `Papers/arxiv_2607_25586/Transient.lean`: `unimodal_snd_of_mem_regionABar_lt_one` (for $(x_0, y_0) \in \bar{A}$ with $x_0 < 1$) and `snd_right_boundary_of_one_le` (for $1 \le \beta$ and $(1, y_0)$ with $1 - \gamma/\beta \le y_0 \le 1$).

## Source & Attribution

- **Title**: *A Minimal Dynamical Model for Incubation–Outbreak Transitions in Social Norm Diffusion*
- **Author(s)**: Run Wang, Leonardo Cianfanelli, Giacomo Como, Wenjun Mei
- **Copyright**: Copyright © 2026 Run Wang, Leonardo Cianfanelli, Giacomo Como, Wenjun Mei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25586 (`arXiv:2607.25586v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

The paper studies a planar ODE model of social norm diffusion in which a population is partitioned into non-supporters ($1 - x$), silent supporters ($x - y$), and vocal public advocates ($y$):
$$\dot x = \alpha(1 - x)y, \qquad \dot y = \beta(x - y)y - \gamma y,$$
rescaled via $\tilde t = \alpha t$ to
$$\dot x = (1 - x)y, \qquad \dot y = \beta(x - y)y - \gamma y$$
on the triangular state space $A = \{(x, y) \in \mathbb{R}^2 : 0 \le y \le x \le 1\}$.

All formalizable results in `draft_R2.tex` (`arXiv:2607.25586v1`) are formalized under standard Lean axioms, including three boundary-condition refinements documented with compiling counterexamples and amended statements in `## Formalization Notes`:

1. **Model setup, well-posedness, and invariant of motion** (`Papers/arxiv_2607_25586/Model.lean`):
   - Positive invariance and compactness of `stateSet`, time-rescaling equivalence between `unscaledField` and `normField`, global $C^\infty$ forward well-posedness and uniqueness (`existsUnique_globalForwardODESol`, `sol`), and monotonicity of $x(t)$ (`monotoneOn_fst_of_mem_stateSet`).
   - Exact conserved quantity `invariantH` ($H_\beta(x, y)$) on $[0, 1) \times [0, 1]$, strict vertical monotonicity $\partial H_\beta / \partial y > 0$ (`hasDerivAt_invariantH_snd`), boundary divergence as $x \to 1^-$ (`tendsto_abs_invariantH_atTop_one`), and trajectory conservation (`invariantH_sol_eq`).
2. **Level-set geometry and curvature estimates** (`Papers/arxiv_2607_25586/LevelSets.lean`):
   - Explicit level-curve parameterization `levelCurve` ($g_\varepsilon(x)$) and equivalence $H_\beta(x, y) = H_\beta(\gamma/\beta, 0) + \varepsilon \iff y = g_\varepsilon(x)$ (`invariantH_eq_iff_eq_levelCurve`).
   - Convexity, affinity, and concavity classification across $\beta \ge 1$ and $\beta < 1$ relative to `thresholdEps` ($\varepsilon_\beta$).
   - Stationary points $(\hat x_\varepsilon, \hat y_\varepsilon)$ on `IsStrictConvexRegime`, endpoint minimizer at $\varepsilon = \varepsilon_\beta$, strict monotonicity in $\varepsilon$ (`hasDerivAt_critX_pos`), linear upper bound `critY_le_pow_mul`, and uniform local quadratic bound `levelCurve_quadratic_bound`.
3. **Equilibria and local stability** (`Papers/arxiv_2607_25586/Equilibria.lean`):
   - Complete characterization of `equilibriumSet` for $\beta \le \gamma$ and $\beta > \gamma$.
   - Lyapunov stability and failure of asymptotic stability on the zero-advocacy continuum (`isLyapunovStable_of_lt_div`, `isLyapunovStableOn_one_zero_of_eq`, `not_isAsympStableOn_zero_snd`), instability on $[\gamma/\beta, 1] \times \{0\}$ when $\beta > \gamma$ (`not_isLyapunovStableOn_of_div_le`), and Jacobian Hurwitz local asymptotic stability of $(1, 1 - \gamma/\beta)$ (`isLocallyAsymptoticallyStable_endemic`).
4. **Global asymptotic behavior** (`Papers/arxiv_2607_25586/Asymptotics.lean`):
   - Subcritical and threshold global convergence (`tendsto_below_threshold_unique`, `tendsto_at_threshold_lt_one_ge_zero`, `tendsto_below_threshold_one`).
   - Supercritical subcritical-basin `basinAs` ($A_s$) invariance and global convergence dichotomy to $(x^*, 0)$ inside $A_s$ (`tendsto_above_threshold_basinAs`) and to $(1, 1 - \gamma/\beta)$ on $A \setminus A_s$ (`tendsto_above_threshold_compl_basinAs`).
5. **Incubation period divergence and transient advocacy profiles** (`Papers/arxiv_2607_25586/Transient.lean`, `Papers/arxiv_2607_25586/Transient/Witnesses.lean`):
   - Unique crossing times `incubationLowerTime` ($t_\varepsilon^-$) and `incubationUpperTime` ($t_\varepsilon^+$), lower bound $t_\varepsilon^+ - t_\varepsilon^- \ge G_\varepsilon / \sqrt{\varepsilon}$ (`incubation_duration_lower_bound`), uniform positivity of $G_\varepsilon$, and divergence as $\varepsilon \to 0^+$ (`incubation_divergence`, `tendsto_incubation_duration_atTop`).
   - Phase-space partition `regionAPlus` ($A_+$), `regionAMinus` ($A_-$), `regionABar` ($\bar{A}$), monotone increasing/decreasing advocacy in $A_+$ and $A_- \cup A_s$, and U-shaped decreasing-then-increasing advocacy in $\bar{A}$ for $x_0 < 1$ (`unimodal_snd_of_mem_regionABar_lt_one`), plus right-boundary decay for $\beta \ge 1$ (`snd_right_boundary_of_one_le`).
   - Joint non-vacuity benchmark witnesses (`exists_phase_partition_witnesses`) and compiling counterexamples for the three boundary-condition refinements (`erratum_critX_deriv_counterexample`, `erratum_below_threshold_counterexample`, `erratum_regionABar_boundary_counterexample`).

## Directory Structure

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2607_25586.lean` | Umbrella module exporting all formalization modules |
| `Papers/arxiv_2607_25586/Model.lean` | Model dynamics, positive invariance, $C^\infty$ flow, and invariant $H_\beta$ |
| `Papers/arxiv_2607_25586/LevelSets.lean` | Level curves $g_\varepsilon$, convexity classification, critical points, and bounds |
| `Papers/arxiv_2607_25586/Equilibria.lean` | Equilibrium classification and Lyapunov / asymptotic stability analysis |
| `Papers/arxiv_2607_25586/Asymptotics.lean` | Subcritical and supercritical global asymptotic convergence theorems |
| `Papers/arxiv_2607_25586/Transient.lean` | Incubation period divergence and transient advocacy monotonicity / unimodality |
| `Papers/arxiv_2607_25586/Transient/Witnesses.lean` | Non-vacuity benchmark witnesses and formalization notes counterexamples |
| `## Formalization Notes` | Compiled-source boundary refinements and counterexample documentation |

## Verification

Build and check the full paper umbrella from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_25586'
lake exe module-system 'Papers.arxiv_2607_25586'
```
