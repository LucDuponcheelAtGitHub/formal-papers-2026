# The petrol station game: the regional average price. A mean field analysis (`arXiv:2605.24241v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The petrol station game: the regional average price. A mean field analysis*
- **Author(s)**: Fabio Bagagiolo, Federico Pontiroli, Ivan Romanò
- **Copyright**: Copyright © 2026 Fabio Bagagiolo, Federico Pontiroli, Ivan Romanò (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24241 (`arXiv:2605.24241v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical results in Sections 2 and 3 of `arXiv:2605.24241v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Stage cost and best-reply well-posedness (`Papers/arxiv_2605_24241/GaussianExpectation.lean`)**:
   - Defines the competition, fidelity, reputation, and absolute-price stage cost terms $c_1, c_2, c_3, c_4$ and total stage cost $c(p_i^-, \tilde p_i, p_i^+)$, and proves that for any standard normal estimation error $\varepsilon_i \sim \mathcal{N}(0, 1)$, $\mathbb{E}[c(p_i^-, \overline p + \sigma_i \varepsilon_i, p)]$ equals the closed-form Gaussian tail expectation $\varphi_{\gamma,\delta}(p)$ (`integral_stageCost_eq_expectedCost`).
   - Proves the first and second derivative formulas $\varphi'_{\gamma,\delta}(p)$ and $\varphi''_{\gamma,\delta}(p)$ and strict convexity of $\varphi_{\gamma,\delta}$ on $\mathbb{R}$ (`hasDerivAt_expectedCost`, `hasDerivAt_expectedCostDeriv`, `strictConvexOn_expectedCost`).
   - Proves coercivity $\lim_{|p| \to \infty} \varphi_{\gamma,\delta}(p) = +\infty$, uniqueness of the critical point $\varphi'_{\gamma,\delta}(p_i^+) = 0$, first-order global optimality, and convergence of single-station best replies as $(\gamma, \delta) \to (0, 0)$ (`tendsto_expectedCost_cocompact`, `existsUnique_isMinOn_expectedCost`, `bestReply_eq_iff`, `tendsto_bestReply_zero`).

2. **Mean-field transition operator, degeneracy, and contraction (`Papers/arxiv_2605_24241/MeanFieldEquilibrium.lean`)**:
   - Defines the regional arithmetic mean $\overline p$, the discrete-time best-reply transition map $G : \mathbb{R}^m \to \mathbb{R}^m$ on canonical `Fin m → ℝ` endowed with the $\ell^\infty$ norm, and mean-field equilibria as fixed points of $G$ (`transitionMap`, `IsMeanFieldEquilibrium`).
   - Proves the structural degeneracy in the unregularized regime $\gamma = \delta = 0$: any equilibrium satisfies $p_i = \overline p$ for all $i$ and $\alpha = \beta$, so no equilibrium exists when $\alpha \neq \beta$, while every constant price profile is an equilibrium when $\alpha = \beta$ (`eq_meanPrice_of_isMeanFieldEquilibrium_zero`, `not_exists_isMeanFieldEquilibrium_zero_of_ne`, `isMeanFieldEquilibrium_zero_iff`).
   - Derives the exact Fréchet derivative and Jacobian entries of $G$ via the implicit function theorem, bounds the $\ell^\infty$ row sums strictly below $1$, proves `ContractingWith` on `Fin m → ℝ`, and deduces existence, uniqueness, and exponential convergence of discrete-time price dynamics to the unique mean-field equilibrium (`hasFDerivAt_transitionMap`, `transitionFDeriv_single`, `transitionFDeriv_row_sum`, `contractingWith_transitionMap`, `existsUnique_isMeanFieldEquilibrium`, `tendsto_iterate_transitionMap`).

3. **Closed-form equilibrium and multi-cluster extension (`Papers/arxiv_2605_24241/ClosedFormAndClusters.lean`)**:
   - Proves the explicit closed-form equilibrium characterization $p_i = (\alpha - \beta)/(2\delta)$ for all $i$, its independence of $\gamma$ and $(\sigma_i)_i$, and the positivity equivalence $p_i > 0 \iff \beta < \alpha$ (`isMeanFieldEquilibrium_iff_eq_const`, `fixedPoint_transitionMap_eq`, `closedFormEquilibrium_pos_iff`).
   - Formalizes the $K$-cluster heterogeneous model of Section 3 with cluster sizes $m_1, \dots, m_K$, total population $m = \sum_\nu m_\nu$, and cluster parameters $(\alpha_\nu, \beta_\nu, \gamma_\nu, \delta_\nu)$, proving $\ell^\infty$ contraction and unique mean-field equilibrium existence (`contractingWith_clusterTransitionMap`, `existsUnique_clusterMeanFieldEquilibrium`, `existsUnique_partitionedClusterEquilibrium`), and verifies joint parameter non-vacuity and equilibrium uniqueness on the 3-cluster Trento calibration of Table 1 ($m = 173$, $m_0 = 64, m_1 = 61, m_2 = 48$, with $\gamma_\nu = 0$) (`existsUnique_trentoThreeClusterEquilibrium`).
   - Empirical fuel price plots, $k$-means clustering runs, and nonlinear least-squares numerical fitting experiments on Autonomous Province of Trento datasets in Section 3 are empirical/numerical procedures and are not formalized as theorems.

## Module Map

- [`Papers/arxiv_2605_24241.lean`](Papers/arxiv_2605_24241/): root export module.
- [`Papers/arxiv_2605_24241/GaussianExpectation.lean`](Papers/arxiv_2605_24241/GaussianExpectation.lean): stage costs, Gaussian expectation, strict convexity, coercivity, and single-station best reply.
- [`Papers/arxiv_2605_24241/MeanFieldEquilibrium.lean`](Papers/arxiv_2605_24241/MeanFieldEquilibrium.lean): mean-field transition map, unregularized degeneracy, implicit-function Jacobian, and $\ell^\infty$ contraction.
- [`Papers/arxiv_2605_24241/ClosedFormAndClusters.lean`](Papers/arxiv_2605_24241/ClosedFormAndClusters.lean): closed-form equilibrium characterization, positivity condition, and multi-cluster contraction.
