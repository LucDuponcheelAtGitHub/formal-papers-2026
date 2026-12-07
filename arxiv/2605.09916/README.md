# The Observable Wasserstein Distance (`arXiv:2605.09916v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The Observable Wasserstein Distance* by Edivaldo Lopes dos Santos, Leandro Vicente Mauri, Washington Mio, and Tom Needham (`arXiv:2605.09916v2`).

## Formalization Notes

The notes below record two minor discrepancies identified while formalizing *The Observable Wasserstein Distance* (`arXiv:2605.09916v2`, `main.tex`), together with compiling Lean counterexamples and amended statements.

### 1. Non-compactness of the full observable space $\Lambda(X)$ on compact $X$

- **Source location**: `arXiv:2605.09916v2`, Section 2 (`main.tex`, line 261, following Example `E:dist`).
- **Note**: Section 2 states that when $X$ is compact, the topology of uniform convergence on compact sets is metrized by the $\|\cdot\|_\infty$ norm and $(\Lambda(X), \|\cdot\|_\infty)$ is compact by the Arzelà–Ascoli theorem. Because every constant function $x \mapsto c$ ($c \in \mathbb{R}$) is $1$-Lipschitz, $\Lambda(X)$ is unbounded in $\|\cdot\|_\infty$ and therefore non-compact whenever $X$ is nonempty.
- **Lean counterexample**: `Papers.arxiv_2605_09916.MetricObservable.not_isCompact_univ` in [`Observables.lean`](Papers/arxiv_2605_09916/Observables.lean) proves `¬ IsCompact (univ : Set (MetricObservable X))` for every nonempty pseudometric space $X$ (including any nonempty compact Polish metric space).
- **Formalized statement**: Restricting to a bounded-anchor slice $\{f \in \Lambda(X) \mid |f(x_0)| \le M\}$ restores equicontinuity and pointwise boundedness, yielding compactness by Arzelà–Ascoli (`Papers.arxiv_2605_09916.MetricObservable.isCompact_setOf_abs_apply_le` and `isCompact_setOf_apply_eq` in [`Observables.lean`](Papers/arxiv_2605_09916/Observables.lean)).

### 2. Empty open set $U = \emptyset$ in the sublevel-set chain exhaustion

- **Source location**: `arXiv:2605.09916v2`, Section 2.2, Proposition `P:chain` (`main.tex`, lines 450–452).
- **Note**: Proposition `P:chain` states that every open set $U \subseteq X$ is the union of an increasing chain $U_1 \subseteq U_2 \subseteq \cdots$ with $U_j = f_j^{-1}((-\infty, r_j))$, $f_j \in \Lambda_\infty(X)$, and $r_j > 0$. Every observable $f_j = \min_{0 \le i \le k} \alpha_i f_{a_i} \in \Lambda_\infty(X)$ vanishes at its anchor points ($f_j(a_0) = 0$), so $a_0 \in f_j^{-1}((-\infty, r_j)) = U_j$ whenever $r_j > 0$. Consequently, no such representation exists when $U = \emptyset$. (This does not affect Theorem `T:injective`, since $\mu(\emptyset) = 0 = \nu(\emptyset)$ holds automatically.)
- **Lean counterexample**: `Papers.arxiv_2605_09916.not_exists_open_chain_empty_real` in [`LipschitzTransform.lean`](Papers/arxiv_2605_09916/LipschitzTransform.lean) proves on the Polish metric space $\mathbb{R}$ that no sequences $(U_j)$, $(f_j)$ in $\Lambda_\infty(\mathbb{R})$, and $(r_j > 0)$ satisfy $\bigcup_j U_j = \emptyset$ with $U_j = f_j^{-1}((-\infty, r_j))$.
- **Amended statements**:
  - `Papers.arxiv_2605_09916.exists_monotone_iUnion_eq_of_isOpen_nonempty` in [`LipschitzTransform.lean`](Papers/arxiv_2605_09916/LipschitzTransform.lean) proves the exact statement with $r_j > 0$ for every nonempty open set $U \subseteq X$.
  - `Papers.arxiv_2605_09916.exists_monotone_iUnion_eq_of_isOpen` in [`LipschitzTransform.lean`](Papers/arxiv_2605_09916/LipschitzTransform.lean) proves the result for every open set $U \subseteq X$ (including $U = \emptyset$ when $X$ is nonempty) upon relaxing $r_j > 0$ to $r_j \ge 0$.

## Source & Attribution

- **Title**: *The Observable Wasserstein Distance*
- **Author(s)**: Edivaldo Lopes dos Santos, Leandro Vicente Mauri, Washington Mio, Tom Needham
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2605.09916 (`arXiv:2605.09916v2`); arXiv math.MG (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2–5 of `arXiv:2605.09916v2` (`main.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms. Section 6 of the preprint presents empirical Python numerical experiments and deep-learning benchmarks (Gaussian classification, random geometric graphs, geodesic spheres, ModelNet10 point clouds, and MNIST point-cloud autoencoders), which lie outside formal theorem scope.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv-2605.09916.lean`](Papers/arxiv_2605_09916/) | Overview | Umbrella module re-exporting all six submodules |
| [`Observables.lean`](Papers/arxiv_2605_09916/Observables.lean) | Sections 2, 2.2, 5 | Space $\Lambda(X)$ of $1$-Lipschitz observables (`MetricObservable`), topology of uniform convergence on compact sets, Arzelà–Ascoli bounded-anchor compactness, distance-to-a-point embedding $a \mapsto f_a$, exponent monotonicity $W_q(X) \to W_p(X)$, weighted anchor-wedge/supremum hierarchies $\Lambda_n(X), \Lambda_\infty(X), \hat{\Lambda}_n(X)$, grid subspaces $\Lambda_n(X, A)$, and weighted Voronoi cells |
| [`LipschitzTransform.lean`](Papers/arxiv_2605_09916/LipschitzTransform.lean) | Sections 2, 2.1, 2.2, 5 | Pushforward transforms $T_\mu, T_\mu^n, D_\mu, T_{\mu, A}^n$, off-compact $L^p$ tail control, Polish continuity and compact-domain $1$-Lipschitz bound for $T_\mu$, countable sublevel-set chains exhausting open sets, and global injectivity of $T_\mu^\infty$ and $T_\mu$ |
| [`MetricCoveringDimension.lean`](Papers/arxiv_2605_09916/MetricCoveringDimension.lean) | Section 3 | Covering dimension by open balls $\xi_X(S)$ and $\xi_X$, closed-subset monotonicity, isometric pair invariance, vanishing on finite sets, comparison with Lebesgue covering dimension, $\xi_{\mathbb{R}} = 1$, support-dimension filtration $\Omega_n(X)$ and stratification $P_d(X)$, and inclusion $E(X) \subseteq \Omega_0(X)$ |
| [`StratifiedInjectivity.lean`](Papers/arxiv_2605_09916/StratifiedInjectivity.lean) | Section 3 | Signed $\Lambda_n(X)$- and $\hat{\Lambda}_n(X)$-sublevel expansions for finite open-ball intersections and bounded-multiplicity unions, and stratified injectivity of $T_\mu^n$ and $\hat{T}_\mu^n$ on $\Omega_n(X)$, $P_n(X)$, empirical measures $E(X)$, and ambient spaces with $\xi_X \le n$ |
| [`ObservableWasserstein.lean`](Papers/arxiv_2605_09916/ObservableWasserstein.lean) | Section 4 | Observable Wasserstein distances $\theta_p$, $\theta_{p,n}$, and $L^q$-averaged variant $\rho_{p,q}$, metric axioms on $W_p(X)$ and $\Omega_{p,n}(X)$, monotonicity chain $\theta_{p,m} \le \theta_{p,n} \le \theta_p \le w_p$, Kantorovich–Rubinstein equality $\theta_1 = w_1$, coupling lifting via gluing, compact-space diameter Hölder bounds, and topological equivalence of $\theta_p$ and $w_p$ for $1 \le p < \infty$ |
| [`DiscreteModel.lean`](Papers/arxiv_2605_09916/DiscreteModel.lean) | Section 5 | Finite $\delta$-covers, measurable grid-projection maps, discrete approximation in $W_p(X)$ within $w_p$-distance $< \delta$, finite-grid identifiability from $T_{\mu, A}^0$ and $T_{\mu, A}^n$, metric separation of $d_{p,n}^A$ on grid-supported laws, and $2\delta$-approximation bounds for $d_{p,n}^A$, $\theta_{p,n}$, $\theta_{p,\infty}$, and $\theta_p$ |
