# Formalization of `arXiv:2605.21922v1`: *Exact Uniform L1 Spacing for Solow--Polasky Diversity on Lines and Ordered Pareto Fronts*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Exact Uniform L1 Spacing for Solow--Polasky Diversity on Lines and Ordered Pareto Fronts*
- **Authors**: Michael T. M. Emmerich, Mahboubeh Nezhadmoghaddam, Jesús Guillermo Falcón Cardona
- **Copyright**: Copyright © 2026 Michael T. M. Emmerich, Mahboubeh Nezhadmoghaddam, Jesús Guillermo Falcón Cardona (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.21922 (`arXiv:2605.21922v1`, submitted 2026-05-21;ENF2026L1v1.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_21922.lean` and `Papers/arxiv_2605_21922/*.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorems, propositions, corollaries, isometric reductions, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2605.21922v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - Exponential similarity matrix $Z_S = (e^{-\beta d(x_i, x_j)})$, Solow--Polasky diversity $D_\beta(S) = \mathbf{1}^\top Z_S^{-1}\mathbf{1}$ bridged to finite metric magnitude (`Metric.finiteMagAt` from `PaperLib.Geometry.MetricMagnitude.Basic`), inverse similarity matrix entry sum formula, and well-definedness on $\mathbb{R}$ and $\ell_1(\mathrm{Fin}\, m)$ for $\beta > 0$ (`Metric.isPosDefAt_real`, `Metric.isPosDefAt_piLp_one` from `PaperLib.Geometry.MetricMagnitude.PositiveDefinite`) (Section 1).
  - Finite Jensen inequality for uniform averages of concave functions (`finite_jensen_uniform_avg`) and its strict-concavity equality characterization (`finite_jensen_uniform_avg_eq_iff`), proved by induction on $n$ (Appendix A).
  - Strict monotonicity and strict concavity of $t \mapsto \tanh(\beta t / 2)$ on $[0, \infty)$ for $\beta > 0$, the adjacent-gap formula $D_\beta(\{x_1, \dots, x_k\}) = 1 + \sum_{i=1}^{k-1} \tanh(\beta \delta_i / 2)$ (`line_gap_formula`, Equation (1)), and Theorem 1 (`unit_line_uniform_spacing`), proving that for $k \ge 2$ and $\beta > 0$ the uniformly spaced grid $S_k^\star = \{0, \frac{1}{k-1}, \dots, 1\}$ uniquely maximizes $D_\beta$ among $k$-point subsets of $[0, 1]$ with maximum $1 + (k - 1)\tanh(\beta / (2(k - 1)))$ (Section 2.1).
  - Baseline-corrected excess kernel diversity $E_K(S) = D_K(S) - 1$, necessity of the singleton baseline $c = 1$ as $b \downarrow 0$ (`baseline_correction_forced`), closed-form two-point and three-point excess diversity formulas (`excessKernelDiversity_pair`, `excessKernelDiversity_triple`), deduction of $K(a + b) = K(a)K(b)$ by branch elimination under monotonicity (`kernel_multiplicative_of_threePoint_additivity`), solution of the continuous Cauchy functional equation on $[0, \infty)$ (`continuous_cauchy_nonneg`), Proposition 1 (`converse_exponential_kernel`) showing adjacent-gap additivity forces $K(t) = e^{-\beta t}$ with unique $\beta = -\log K(1) > 0$, and verification that every exponential kernel satisfies three-point excess additivity (`excessKernelDiversity_exp_threePoint_add`) (Section 2.2 and Appendix B).
  - Ordered $\ell_1$ curves $\gamma : [a, b] \to \ell_1(\mathrm{Fin}\, m)$ with monotone coordinates, sign vector $\sigma \in \{-1, +1\}^m$, accumulated scalar coordinate $\phi(t) = \sum_{r=1}^m \sigma_r(\gamma_r(t) - \gamma_r(a))$, total $\ell_1$ length $L = \phi(b) = \|\gamma(b) - \gamma(a)\|_1$ (Definition 1), distance identity $\|\gamma(t) - \gamma(s)\|_1 = |\phi(t) - \phi(s)|$ and explicit `IsometryEquiv` between $\gamma([a, b])$ and $[0, L]$ (Proposition 2), uniform $\ell_1$ spacing theorem on ordered curves of length $L > 0$ (Theorem 2), and specialization to continuous monotone biobjective Pareto fronts $\gamma(t) = (f_1(t), f_2(t))$ with $\phi(t) = (f_1(t) - f_1(a)) + (f_2(a) - f_2(t))$ (Corollary 1) (Section 3).
  - Discrete ordered $\ell_1$ candidate sets (`IsOrderedL1Finset`) and monotone biobjective finite fronts (`IsMonotoneBiobjectiveFinset`), isometric embedding into $\mathbb{R}$ preserving Solow--Polasky diversity for every subset $S \subseteq C$, the $70$-point quadratic Pareto front $p_i = (x_i, 1 - x_i^2)$ with induced line coordinate $t_i = x_i^2 + x_i - 1 \in [-1, 1]$, continuous upper bound $1 + 9\tanh(\beta / 9)$ and endpoint-anchored mean gap $2 / 9$ for $k = 10$, and the disconnected ZDT3 Pareto front $f_2(x) = 1 - \sqrt{x} - x\sin(10\pi x)$ isometric reduction via $s = f_1 - f_2$ (Section 4).
- **Computational illustration boundary**: The discrete dynamic-programming search outputs ($I^\star$) and decimal approximations reported in Section 4.1–4.2 and Figures 2–3 are numerical examples rather than formal theorem claims.

## Module Mapping

| Source Section (`ENF2026L1v1.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1, §2.1 (`\label{sec:unit-line-theory}`, Eq. `\label{eq:line-formula}`, Theorem 1 `\label{thm:unit-line-uniform}`), Appendix A | Solow--Polasky diversity, finite Jensen inequality & equality characterization, concavity of $\tanh(\beta t / 2)$, adjacent-gap formula, unique uniform spacing on $[0, 1]$ | [`LineSpacing.lean`](Papers/arxiv_2605_21922/LineSpacing.lean) |
| §2.2 (`\label{sec:exponential-kernel-uniqueness}`, Proposition 1 `\label{prop:converse-exponential-kernel}`), Appendix B | Baseline-corrected excess diversity, 2-point & 3-point formulas, multiplicativity, continuous Cauchy equation on $[0, \infty)$, exponential kernel characterization | [`KernelUniqueness.lean`](Papers/arxiv_2605_21922/KernelUniqueness.lean) |
| §3 (`\label{sec:ordered-l1-curves}`, Def. 1, Proposition 2 `\label{prop:l1-isometry}`, Theorem 2 `\label{thm:l1-curve-uniform}`, Corollary 1 `\label{cor:biobjective-pareto-fronts}`) | Ordered $\ell_1$ curves, accumulated length coordinate $\phi$, interval isometry, uniform $\ell_1$ spacing on ordered curves & biobjective Pareto fronts | [`OrderedL1Curves.lean`](Papers/arxiv_2605_21922/OrderedL1Curves.lean) |
| §4 (`\label{sec:finite-front-examples}`, §4.1–4.2) | Discrete ordered $\ell_1$ & monotone biobjective reductions, $70$-point quadratic front ($k = 10$ bound & mean gap $2/9$), disconnected ZDT3 reduction | [`FiniteFrontExamples.lean`](Papers/arxiv_2605_21922/FiniteFrontExamples.lean) |
| Umbrella re-export | Re-exports all four modules under `namespace Papers.arxiv_2605_21922` | [`Papers/arxiv_2605_21922.lean`](Papers/arxiv_2605_21922/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2605_21922'
lake exe module-system 'Papers.arxiv_2605_21922'
```
