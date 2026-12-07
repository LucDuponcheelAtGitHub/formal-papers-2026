# Formalization of *A note on the first variation of the total mass* (`arXiv:2607.07094`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Xiaomei Sun and Anqiang Zhu, *A note on the first variation of the total mass* (`arXiv:2607.07094`), proving the $L_p$-first variation formula for the total mass of log-concave functions without any extra Hessian determinant compatibility condition.

## Formalization Notes

Notes on statement discrepancies encountered while formalizing Xiaomei Sun and Anqiang Zhu, *A note on the first variation of the total mass* (`arXiv:2607.07094`).

### 1. Lower Boundedness of $u^*$ in Lemma 2.6

- **Source location**: `A_note_on_first_variation_of_logconcave_mass.tex` (`arXiv:2607.07094`), Section 2, Lemma 2.6 (`\label{lem:linearlower}`, lines 233–239).
- **Source statement**: For any $u \in \mathscr{L}$ (where $\mathscr{L}$ consists of all proper convex functions $u : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ satisfying $\lim_{|x| \to +\infty} u(x) = +\infty$), the source states: *"Its conjugate $u^*$ is proper and bounded below everywhere on $\mathbb{R}^n$."*
- **Note**: In extended-real convex analysis, properness of $u^*$ means $u^*(y) > -\infty$ everywhere (`u* y ≠ ⊥`) and $\mathrm{dom}(u^*) \neq \emptyset$. While $u^*$ is indeed proper and finite at $0$, $u^*$ need not be uniformly bounded below on $\mathbb{R}^n$ unless $0 \in \mathrm{dom}(u)$ (which holds for every $u \in \mathscr{L}_0$, since $u(0) = 0$). When $0 \notin \mathrm{dom}(u)$, $u^*$ can be an unbounded affine function.
- **Counterexample**: On $\mathbb{R}$ ($n = 1$), let $u = \iota_{\{1\}}$ defined by $u(1) = 0$ and $u(x) = +\infty$ for $x \neq 1$. Then $u$ is proper convex and $\lim_{|x| \to \infty} u(x) = +\infty$, so $u \in \mathscr{L}$. However, its Fenchel conjugate is $u^*(y) = \sup_{x \in \mathbb{R}} (x y - u(x)) = y$, which is not bounded below on $\mathbb{R}$.
- **Formalization**:
  - `exists_linear_lower_bound_of_inClassL` (`ConvexPrelims.lean`) proves linear lower growth $u(x) \ge a \|x\| + b$ ($a > 0$) and properness of $u^*$ ($u^*(y) \neq \bot$ everywhere and $u^*(0) \neq \top$) for every $u \in \mathscr{L}$.
  - `exists_bddBelow_fenchelConjugate_of_inClassL_of_apply_zero_ne_top` and `exists_bddBelow_fenchelConjugate_of_inClassL0` (`ConvexPrelims.lean`) prove uniform lower boundedness $\inf_{y \in E} u^*(y) > -\infty$ whenever $0 \in \mathrm{dom}(u)$ (and in particular for all $u \in \mathscr{L}_0$).
  - `not_bddBelow_fenchelConjugate_indicator_singleton` (`FirstVariation.lean`) formalizes the counterexample $u = \iota_{\{1\}} \in \mathscr{L}$ with $u^*(y) = y$ unbounded below.

## Source & Attribution

- **Title**: *A note on the first variation of the total mass*
- **Author(s)**: Xiaomei Sun, Anqiang Zhu
- **Copyright**: Copyright © 2026 Xiaomei Sun, Anqiang Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07094 (`arXiv:2607.07094v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, appendix integral-differentiation theorems, and main variational theorems in `Papers.arxiv_2607_07094` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Overview

- [`Papers/arxiv_2607_07094.lean`](Papers/arxiv_2607_07094/): Umbrella export module for `Papers.arxiv_2607_07094`.
- [`Defs.lean`](Papers/arxiv_2607_07094/Defs.lean): Total mass functional $J$, log-concave potential classes ($\mathcal{C}$, $\mathscr{L}$, $\mathscr{A}$, $\mathscr{L}_0$, $\mathscr{A}_0$, $\mathscr{L}_0'$, $\mathscr{A}_0'$), $L_p$ Asplund sum $\varphi \Box_p \psi$ and $p$-scaling $\varphi \cdot_p \alpha$, Legendre-type pairs, admissible $p$-perturbations, the $L_p$-first variation $\delta J_p$, and the Legendre pushforward measure $\mu(f, \cdot)$ (Sections 1 and 2).
- [`AppendixDiffIntegral.lean`](Papers/arxiv_2607_07094/AppendixDiffIntegral.lean): Differentiation under the integral sign over compact sets (`hasDerivWithinAt_setIntegral_of_isCompact`) and over finite-dimensional normed spaces under uniform tail convergence (`hasDerivWithinAt_integral_of_tendstoUniformly`) (Section 4 Appendix).
- [`ConvexPrelims.lean`](Papers/arxiv_2607_07094/ConvexPrelims.lean): Linear lower growth in $\mathscr{L}$, $L_p$ radial path properties, monotonicity of $\varphi_t$ and $e^{-\varphi_t}$, Legendre-type duality, closure of $\mathscr{L}_0'$ under Fenchel conjugation and $L_p$ Asplund combination, and the radial lower bound for admissible $p$-perturbations (Section 2).
- [`GradientConvergence.lean`](Papers/arxiv_2607_07094/GradientConvergence.lean): Locally uniform convergence (`tendstoLocallyUniformlyOn_of_convexOn_tendsto`) and compact uniform gradient convergence (`tendstoUniformlyOn_gradient_of_convexOn_tendsto`) for pointwise convergent differentiable convex functions (Section 2).
- [`TimeDerivative.lean`](Papers/arxiv_2607_07094/TimeDerivative.lean): Full-generality $\mathscr{L}_0$ monotonicity (`lpAsplundPath_antitone_of_inClassL0`), compact uniform convergence (`tendstoUniformlyOn_lpAsplundPath`), joint continuity (`continuousOn_lpAsplundPath`), and explicit time derivative $\frac{d}{dt}\varphi_t(x)$ for $t > 0$ and at $t = 0^+$ (`hasDerivWithinAt_lpAsplundPath`, `hasDerivAt_lpAsplundPath`) (Sections 2 and 3).
- [`UniformEstimates.lean`](Papers/arxiv_2607_07094/UniformEstimates.lean): Joint continuity of the perturbation integrand $F(s, x)$ away from $x = 0$ and at $x = 0$ (`continuousOn_perturbationIntegrand_offZero`, `tendsto_perturbationIntegrand_zero`), admissibility upper bound (`perturbationIntegrand_le_inv_mul_lpRadialPath`), and uniform linear lower growth $\varphi_s(x) \ge a \|x\| + b$ for $s \in [0, 1]$ (`exists_uniform_linear_lower_bound_lpAsplundPath`) (Section 3).
- [`FirstVariation.lean`](Papers/arxiv_2607_07094/FirstVariation.lean): Uniform tail convergence of the variation integral (`tendstoUniformly_setIntegral_compl_ball_perturbationIntegrand`), the main $L_p$-first variation identities (`hasFirstVariationLp_of_inClassL0Prime`, `firstVariationLp_eq_integral`, `firstVariationLp_eq_integral_legendreMeasure`), Gaussian domain instantiation (`inClassL0Prime_halfNormSqPotential`, `isAdmissiblePerturbation_halfNormSqPotential`), and a counterexample for general $u \in \mathscr{L}$ in Lemma 2.6 (`not_bddBelow_fenchelConjugate_indicator_singleton`) (Sections 1–3).
- `## Formalization Notes`: Statement discrepancy note and counterexample for Lemma 2.6.
