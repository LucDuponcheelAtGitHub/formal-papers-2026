# Finite-sample Borel--Cantelli inequalities under mixing conditions

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chatchawan Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing conditions* (`arXiv:2604.23791v3`).

## Formalization Notes

Source paper: Chatchawan Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing conditions*, `arXiv:2604.23791v3`, `manuscript.tex`.

### 1. Nonnegativity of $\varphi_{\star}$ at $M = 1$ in Lemma 2.4 (`lem:phiapprox`)

- **Location in source**: `manuscript.tex`, Section 2 (`sec:prelim`), Lemma 2.4 (`lem:phiapprox`, eq. (3), `eq:phiapprox`).
- **Statement in source**: For sub-$\sigma$-algebras $\mathcal{A}_1, \dots, \mathcal{A}_M$ satisfying
  $$\varphi\!\bigl(\sigma(\mathcal{A}_1 \cup \dots \cup \mathcal{A}_r),\, \mathcal{A}_{r+1}\bigr) \le \varphi_{\star} \qquad (1 \le r \le M - 1),$$
  events $C_j \in \mathcal{A}_j$, and $u_j := \mathbb{P}(C_j)$, the lemma asserts
  $$\mathbb{P}\!\Bigl(\bigcap_{j=1}^M C_j^c\Bigr) \le \prod_{j=1}^M \min(1, 1 - u_j + \varphi_{\star}) \le \exp\!\Bigl(-\sum_{j=1}^M (u_j - \varphi_{\star})_+\Bigr)$$
  without explicitly stating $0 \le \varphi_{\star}$.
- **Mathematical issue at $M = 1$**: For $M \ge 2$, the condition at $r = 1$ forces $0 \le \varphi(\mathcal{A}_1, \mathcal{A}_2) \le \varphi_{\star}$, so $0 \le \varphi_{\star}$ holds automatically. When $M = 1$, however, the range $1 \le r \le 0$ is empty, so $\varphi_{\star}$ may be negative. Taking $(\Omega, \mathcal{F}, \mathbb{P})$ to be a fair coin toss on `Bool`, $M = 1$, $C_1 = \{\mathrm{true}\}$ ($u_1 = 1/2$), and $\varphi_{\star} = -1/2$ satisfies every hypothesis vacuously while
  $$\mathbb{P}(C_1^c) = \frac{1}{2} > 0 = \min(1, 1 - u_1 + \varphi_{\star}) \quad \text{and} \quad \mathbb{P}(C_1^c) = \frac{1}{2} > e^{-1} = \exp\bigl(-(u_1 - \varphi_{\star})_+\bigr).$$
- **Formalized counterexample & adjusted formulation** (in `Papers/arxiv_2604_23791/ElementaryInequalities.lean`):
  - `exists_counterexample_phi_approx_indep_neg_phiStar` exhibits the explicit fair-Bernoulli counterexample at $M = 1$ with $\varphi_{\star} = -1/2$.
  - `measureReal_biInter_Icc_compl_le_of_phiMixing` establishes both inequalities for all $M \ge 1$ under the explicit hypothesis $0 \le \varphi_{\star}$.
  - `measureReal_biInter_Icc_compl_le_of_phiMixing_of_two_le` establishes both inequalities for all $M \ge 2$ without any explicit sign hypothesis on $\varphi_{\star}$.
  - `measureReal_biInter_Icc_compl_le_unpenalized_first_of_phiMixing` establishes the unpenalized-first-factor bound $\mathbb{P}(\bigcap_{j=1}^M C_j^c) \le (1 - u_1) \prod_{j=2}^M \min(1, 1 - u_j + \varphi_{\star})$ for all $M \ge 1$ without any sign assumption on $\varphi_{\star}$.

## Source & Attribution

- **Title**: *Finite-sample Borel--Cantelli inequalities under mixing conditions*
- **Author(s)**: Chatchawan Panraksa
- **Copyright**: Copyright © 2026 Chatchawan Panraksa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.23791 (`arXiv:2604.23791v3`); DOI: https://doi.org/10.1016/j.spl.2026.110902; Statistics & Probability Letters 239 (2026), 110902
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source manuscript. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

Every definition, lemma, proposition, theorem, corollary, and remark in Sections 2--4 of `manuscript.tex` (`arXiv:2604.23791v3`) is formalized in Lean 4 inside `namespace Papers.arxiv_2604_23791` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Several modules also include supplemental extensions (e.g., $\beta$-, $\rho$-, and $\psi$-mixing definitions, $L^\infty$ Davydov covariance bounds, weighted local overlaps, finite-window rate corollaries, polynomial $\alpha$-mixing bounds, and numerical table checks for the two-state Markov chain).

In Section 2 (`sec:prelim`), Lemma 2.4 (`lem:phiapprox`) is formalized with the explicit boundary hypothesis $0 \le \varphi_{\star}$ when $M = 1$ (and automatically without sign assumption for all $M \ge 2$); see `## Formalization Notes` for the $M = 1$ counterexample when $\varphi_{\star} < 0$.

## Module Map

- [`Papers/arxiv_2604_23791.lean`](Papers/arxiv_2604_23791/): Top-level umbrella importing all submodules below.
- [`MixingPreliminaries.lean`](Papers/arxiv_2604_23791/MixingPreliminaries.lean): Section 2 (`sec:prelim`) generated event $\sigma$-algebras ($\sigma(A_k : k \in J)$, $\mathcal{F}_a^b$, $\mathcal{F}_a^\infty$), cumulative marginal mass $S_N$, index-set distance, $\alpha$- and $\varphi$-mixing coefficients (Definition 2.1, `def:coeff`, ambient and finite restricted), empty-range small-$N$ bound, monotonicity, filtration/process inheritance, the $\alpha \le \varphi$ hierarchy, and supplemental $\beta/\rho/\psi$-mixing definitions.
- [`MDependence.lean`](Papers/arxiv_2604_23791/MDependence.lean): Section 2, Remark 2.2 (`rem:mdep`) equivalence between separated-subcollection $m$-dependence and past--future independence, and vanishing of $\varphi(n)$ and $\alpha(n)$ at lags $n > m$.
- [`ElementaryInequalities.lean`](Papers/arxiv_2604_23791/ElementaryInequalities.lean): Section 2 (`sec:prelim`) product-to-exponential bound (Lemma 2.3, `lem:prodexp`), $\varphi$-mixing approximate-independence inequality (Lemma 2.4, `lem:phiapprox`, including the $M = 1$ counterexample when $\varphi_\star < 0$ and unpenalized-first-factor refinement), strong-mixing event and indicator-covariance inequalities (Lemma 2.5, `lem:alpha`, plus supplemental $L^\infty$ Davydov covariance and finite-set additive-error recursion lemmas), and the residue-class blocking partition $J_r(L)$.
- [`FirstOrderMixingBounds.lean`](Papers/arxiv_2604_23791/FirstOrderMixingBounds.lean): Sections 3.1, 3.2, and 4 first-order $\varphi$-mixing inequality (Theorem 3.1, `thm:phi`), $m$-dependent recovery at $L = m$, optimized exponent $\Psi(N, \varphi)$ and finite-range reduction $0 \le L \le N - 1$ (Corollary 3.2, `cor:opt`), first-order $\alpha$-mixing inequality (Theorem 3.3, `thm:alpha`), and supplemental lower-mass $\alpha$-mixing and finite-window rate corollaries (`massWindow`).
- [`SecondOrderBonferroni.lean`](Papers/arxiv_2604_23791/SecondOrderBonferroni.lean): Section 3.3 second-order $\varphi$-mixing Bonferroni inequality (Theorem 3.4, `thm:second`) via shifted length-$L$ blocks, $m$-dependent recovery for $m \ge 2$, and supplemental weighted-overlap ($T_{L-1}^{\mathrm{w}}$) and uniform local-overlap criteria.
- [`Sharpness.lean`](Papers/arxiv_2604_23791/Sharpness.lean): Section 3.4 optimality $c_m^* = 1/(m+1)$ for $m$-dependent sequences (Proposition 3.5, `prop:sharp`) via i.i.d. Bernoulli block families, asymptotic Poisson-regime attainment, and universal spacing-constant sharpness on zero-residual $\varphi$- and $\alpha$-mixing subclasses (Corollary 3.6, `cor:sharpmix`).
- [`TwoStateMarkovChain.lean`](Papers/arxiv_2604_23791/TwoStateMarkovChain.lean): Section 4 (`sec:ex`) stationary irreducible aperiodic two-state Markov chain on $\{0, 1\}$, exact $n$-step transition probabilities, normalized total-variation convergence, exact $\varphi_X(n)$ (and supplemental $\alpha_X(n)$), exact stationary union probability $1 - \frac{b}{a+b}(1 - a)^{N-1}$, and supplemental stationary lag-$d$ pairwise overlap.
- [`GeometricAndPolynomialMixing.lean`](Papers/arxiv_2604_23791/GeometricAndPolynomialMixing.lean): Section 4 (`sec:ex`) geometrically $\varphi$-mixing union bounds (Proposition 4.1, `prop:geom`), two-state Markov chain bounds (plus supplemental optimized bound and numerical table verification), supplemental polynomially $\alpha$-mixing union bounds, and comparisons with the Chung--Erdős finite union bound and Kochen--Stone limsup inequality.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2604_23791'
lake exe axioms --module 'Papers.arxiv_2604_23791'
```
