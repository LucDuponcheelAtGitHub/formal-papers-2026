# Formalization of *On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations* (`arXiv:2608.22060v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Quadratic Convergence Claim in Corollary 3.2(b) (`TemplateIJMCS.tex`, lines 197 and 230–234)

- **Source location**: `TemplateIJMCS.tex` (`arXiv:2608.22060v1`), Section 3, Subsection 3.1, Corollary 3.2(b) (line 197: *"Under the assumptions of the above theorem, the convergence is quadratic."*) and its proof (lines 230–234: $\lvert x_{k+1} - \alpha \rvert = \lvert T(x_k) - \alpha \rvert \le M C \lvert x - \alpha \rvert^2$).
- **Note**: Under the hypotheses of Theorem 3.1 alone, the modified Newton (chord) iteration $x_{k+1} = T(x_k) = x_k - [f'(x_0)]^{-1} f(x_k)$ converges to the unique root $\alpha \in B_\delta(x_0)$ with $q$-order at least $1$ (linearly with contraction factor $C M \delta \le 1/2$, as stated in Corollary 3.2(a)), rather than $q$-order $2$ (quadratically) in general. Expanding $f(x_k) - f(\alpha) - f'(x_0)(x_k - \alpha)$ around $\alpha$ gives
  $$T(x_k) - \alpha = -[f'(x_0)]^{-1}\Bigl(\bigl(f(x_k) - f(\alpha) - f'(\alpha)(x_k - \alpha)\bigr) + \bigl(f'(\alpha) - f'(x_0)\bigr)(x_k - \alpha)\Bigr),$$
  which retains a first-order remainder term $-[f'(x_0)]^{-1}(f'(\alpha) - f'(x_0))(x_k - \alpha)$ whenever $f'(\alpha) \ne f'(x_0)$ (consistent with the discussion following equation (3.9) on lines 241–245 and the linear empirical rates observed in Table 1, lines 263–268).
- **Lean 4 counterexample**: Formalized in [`Papers.arxiv_2608_22060.modifiedNewton_not_always_quadratic_counterexample`](Papers/arxiv_2608_22060/ConvergenceOrder.lean) for $f : \mathbb{R} \to \mathbb{R}$, $f(x) = x^2 - 1$, on the open domain $U = \mathbb{R}$ starting at $x_0 = 11/10$ with global derivative Lipschitz constant $C = 2$. Every hypothesis of Theorem 3.1 holds ($M = 5/11$, $\eta = 21/220$, $h = 21/242 \le 1/4$, and $B_\delta(x_0) \subset \mathbb{R}$), and $\alpha = 1 \in B_\delta(x_0)$ is the unique root, yet
  $$x_{k+1} - 1 = (x_k - 1)\frac{6/5 - x_k}{11/5} \ge \frac{1}{22}(x_k - 1) > 0 \quad \text{for all } k \in \mathbb{N},$$
  with $(x_{k+1} - 1)/(x_k - 1) \to 1/11 > 0$, disproving $q$-order at least $2$ (`ConvergesWithQOrderAtLeast ... 1 2`) as well as $Q$-superlinear convergence.
- **Amended formal statement**: Formalized in [`Papers.arxiv_2608_22060.modifiedNewton_error_bound_and_quadratic_of_fderiv_eq`](Papers/arxiv_2608_22060/ConvergenceOrder.lean), establishing the sharp mixed linear-quadratic error bound
  $$\|x_{k+1} - \alpha\| \le \|[f'(x_0)]^{-1}\| \, \|f'(\alpha) - f'(x_0)\| \, \|x_k - \alpha\| + \frac{\|[f'(x_0)]^{-1}\| C}{2} \|x_k - \alpha\|^2$$
  under Theorem 3.1's hypotheses, and deducing $q$-quadratic convergence ($\|x_{k+1} - \alpha\| \le (\|[f'(x_0)]^{-1}\| C / 2) \|x_k - \alpha\|^2$) under the additional condition $f'(\alpha) = f'(x_0)$ (in particular when $x_0 = \alpha$ or $C = 0$).

### 2. Continuous Extension of the Invariant Radius $\delta$ at $h = 0$ (`TemplateIJMCS.tex`, lines 130 and 178–181)

- **Source location**: `TemplateIJMCS.tex` (`arXiv:2608.22060v1`), Section 3, Subsection 3.1, Theorem 3.1 (line 130: $\delta = \|[f'(x_0)]^{-1} f(x_0)\| \bigl((1 - \sqrt{1 - 4h}) / (2h)\bigr) \ge 0$) and its proof (lines 178–181, defining $\delta = \eta \tau$ where $\tau$ is the smallest root of $h\tau^2 - \tau + 1 = 0$).
- **Note**: When $h = C M \eta = 0$ (which occurs either when $f(x_0) = 0$, giving $\eta = 0$, or when $C = 0$ with $f(x_0) \ne 0$, i.e., $f$ is affine on $U$), the raw ratio $(1 - \sqrt{1 - 4h})/(2h)$ has a $0/0$ removable singularity (and in Lean's totalized real division `0 / 0 = 0`, which would falsely collapse $\delta$ to $0 < \eta$ when $C = 0$ and $f(x_0) \ne 0$). In [`Papers.arxiv_2608_22060.modifiedNewtonRadius`](Papers/arxiv_2608_22060/ModifiedNewton.lean), $\delta$ is continuously extended by setting $\delta = \eta$ at $h = 0$, matching $\lim_{h \to 0^+} \eta (1 - \sqrt{1 - 4h})/(2h) = \eta$, the unique root $\tau = 1$ of $0 \cdot \tau^2 - \tau + 1 = 0$ (line 178), and the rationalized formula $\delta = \eta \cdot 2 / (1 + \sqrt{1 - 4h})$ valid for all $h \le 1/4$ (proved in `modifiedNewtonRadius_eq_rationalized`).

## Source & Attribution

- **Title**: *On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations*
- **Author(s)**: Sanwar Ahmad, Joy Watson, Mohammad Tabanjeh
- **Copyright**: Copyright © 2026 Sanwar Ahmad, Joy Watson, Mohammad Tabanjeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22060 (`arXiv:2608.22060v1`); DOI: https://doi.org/10.3390/appliedmath6110190; AppliedMath, 6(11) (2026) 190
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical results in Sanwar Ahmad, Joy Watson, and Mohammad Tabanjeh, *On Convergence of an Accelerated Modified Newton Method for Nonlinear Equations* (`arXiv:2608.22060v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included in formal scope**:
  - Section 2 definitions of $q$-order convergence (`ConvergesWithQOrderAtLeast`) and the empirical convergence-rate estimator (`empiricalConvergenceRate`), bridges to `Optimization.ConvergesQLinearlyTo` and `Optimization.ConvergesQSuperlinearlyTo`, and the second-order Taylor error bound for classical scalar Newton iteration.
  - Section 3 Banach-space modified Newton (chord) operator $T(x) = x - [f'(x_0)]^{-1} f(x)$, scalar specialization, Kantorovich-type parameters $(M, \eta, h, \delta)$ (including continuous extension $\delta = \eta$ at $h = 0$), invariant closed-ball and contraction estimates, and **Theorem 3.1** (`modifiedNewton_existsUnique_and_tendsto`).
  - Section 3 **Corollary 3.2(a)** (`modifiedNewton_converges_atLeast_linear`, establishing linear contraction factor $C M \delta \le 1/2$), the scalar fixed-point derivative criterion (`scalarModifiedNewton_deriv_lt_one_imp`), the sharp linear-quadratic error bound and repaired **Corollary 3.2(b)** (`modifiedNewton_error_bound_and_quadratic_of_fderiv_eq`), and a compiling counterexample (`modifiedNewton_not_always_quadratic_counterexample`) showing why unamended Corollary 3.2(b) requires $f'(\alpha) = f'(x_0)$ (see `## Formalization Notes`).
- **Outside formal proof scope**:
  - Section 4 MATLAB runtime and empirical iteration count tables (`Table 1`).

## Section-to-Module Mapping

| Source Section (`TemplateIJMCS.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Preliminary (Defs. 2.1–2.2, eqs. (1.1), (2.2)–(2.6)) & §3 eq. (3.9) | [`Papers/arxiv_2608_22060/Preliminaries.lean`](Papers/arxiv_2608_22060/Preliminaries.lean) | `ConvergesWithQOrderAtLeast`, `empiricalConvergenceRate`, `empiricalConvergenceRate_eq_of_pow_law`, `norm_scalarClassicalNewtonStep_sub_le`, `scalarModifiedNewton_deriv_lt_one_imp` |
| §3 Modified Newton Method & Theorem 3.1 (eq. (3.8)) | [`Papers/arxiv_2608_22060/ModifiedNewton.lean`](Papers/arxiv_2608_22060/ModifiedNewton.lean) | `modifiedNewtonStep`, `modifiedNewtonIter`, `scalarModifiedNewtonStep`, `modifiedNewtonParam`, `modifiedNewtonRadius`, `modifiedNewtonStep_mapsTo_closedBall`, `norm_modifiedNewtonStep_sub_le_on_closedBall`, `modifiedNewton_existsUnique_and_tendsto` |
| §3.1 Corollary 3.2(a)–(b) & Counterexample | [`Papers/arxiv_2608_22060/ConvergenceOrder.lean`](Papers/arxiv_2608_22060/ConvergenceOrder.lean) | `modifiedNewtonIter_mem_closedBall`, `modifiedNewton_converges_atLeast_linear`, `norm_modifiedNewtonStep_sub_root_le`, `modifiedNewton_error_bound_and_quadratic_of_fderiv_eq`, `modifiedNewton_not_always_quadratic_counterexample` |
