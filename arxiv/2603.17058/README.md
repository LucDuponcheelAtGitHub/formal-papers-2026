# Asymmetric Nash Seeking via Best Response Maps (`arXiv:2603.17058v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence
and Robustness to Inexact Reaction Models"* by Mahdis Rabbani, Navid Mojahed, and Shima Nazari
(`arXiv:2603.17058v1`).

## Formalization Notes

All formalizable mathematical definitions, assumptions, and theorems in *Asymmetric Nash Seeking
via Best Response Maps: Global Linear Convergence and Robustness to Inexact Reaction Models* by
Mahdis Rabbani, Navid Mojahed, and Shima Nazari (`arXiv:2603.17058v1`, `root.tex`) are formalized
under standard Lean axioms. Two boundary clarifications on the contraction factor
$\rho(\alpha) = \sqrt{1 - 2\alpha m + \alpha^2 L_G^2}$ in Theorems 3 and 4 are recorded below,
together with formal counterexamples in `Papers/arxiv_2603_17058/Counterexamples.lean` and sharp
repairs in `LinearConvergence.lean` and `Robustness.lean`.

### 1. Lower Endpoint of $\rho(\alpha)$ When $m = L_G$ (`root.tex:666, 738, 962`)

- **Source statement**: Theorem 3 (`root.tex:666`), its proof
  (`root.tex:738`), and Theorem 4 (`root.tex:962`) state that for
  $m = \mu - L_{12} L_2 > 0$, $L_G = L_1 + L_{12} L_2$, and any stepsize
  $\alpha \in (0, 2m / L_G^2)$, the squared factor $q(\alpha) = 1 - 2\alpha m + \alpha^2 L_G^2$ and
  contraction modulus $\rho(\alpha) = \sqrt{q(\alpha)}$ satisfy $q(\alpha) \in (0, 1)$ and
  $\rho(\alpha) \in (0, 1)$.
- **Boundary behavior**: Completing the square gives
  $$q(\alpha) = \left(\alpha L_G - \frac{m}{L_G}\right)^2 + \left(1 - \frac{m^2}{L_G^2}\right).$$
  When $m = L_G$ (which occurs whenever $\mu = L_1$ and $L_{12} L_2 = 0$; note Assumption B.4
  allows $L_2 \ge 0$), choosing the admissible midpoint stepsize
  $\alpha = m / L_G^2 = 1 / m \in (0, 2m / L_G^2)$ gives $q(\alpha) = 0$ and
  $\rho(\alpha) = 0 \notin (0, 1)$, corresponding to exact one-step convergence.
- **Formal counterexample**: `exists_nondegenerate_game_contractionFactor_eq_zero`
  (`Counterexamples.lean`) instantiates the compact convex intervals
  $\mathrm{X}_1 = \mathrm{X}_2 = [-1, 1] \subseteq \mathbb{R}$ with
  $J_1(x_1, x_2) = \frac{1}{2} x_1^2 + x_1 x_2$, $\mathrm{BR}_2(x_1) = 0$, and exact constants
  $\mu = 1 > 0$, $L_1 = 1 > 0$, $L_{12} = 1 > 0$, $L_2 = 0 \ge 0$. All standing and local
  assumptions of Theorems 3 and 4 hold with $\mu = 1 > 0 = L_{12} L_2$ and $2m / L_G^2 = 2$, yet
  at $\alpha = 1 \in (0, 2)$ one has $q(1) = 0$ and $\rho(1) = 0 \notin (0, 1)$.
- **Formalization**: `contractionFactor_mem_Ico` (`LinearConvergence.lean`), `linear_convergence`,
  and `robust_inexact` (`Robustness.lean`) establish $\rho(\alpha) \in [0, 1)$, under which
  $1 - \rho(\alpha) > 0$ and all contraction, linear convergence, and $O(\varepsilon)$ neighborhood
  inequalities hold verbatim. In addition, `contractionFactor_mem_Ioo_of_lt` proves the strict
  membership $\rho(\alpha) \in (0, 1)$ whenever $m < L_G$ (for instance whenever $\mu < L_1$ or
  $L_{12} L_2 > 0$ on a nontrivial feasible set $\mathrm{X}_1$).

### 2. Singleton Feasible Sets and Nonnegativity of $q(\alpha)$ (`root.tex:618–667, 947–963`)

- **Source statement**: Assumption A.1 (`root.tex:335–338`) requires
  $\mathrm{X}_1$ and $\mathrm{X}_2$ to be nonempty, convex, and compact, which permits singleton
  sets $\mathrm{X}_1 = \{x_0\}$, while Assumption C.1 (`root.tex:618–624`) requires $\|\nabla_{x_1} J_1(x_1, x_2) - \nabla_{x_1} J_1(y_1, x_2)\| \le
  L_1 \|x_1 - y_1\|$ for all $x_1, y_1 \in \mathrm{X}_1$.
- **Boundary behavior**: Whenever $\mathrm{X}_1$ contains at least two distinct points
  (`X₁.Nontrivial`), combining $\mu$-strong convexity (Assumption B.1) with $L_1$-smoothness
  (Assumption C.1) and the Cauchy--Schwarz inequality automatically implies $\mu \le L_1$ and hence
  $0 < m \le L_G$, which guarantees $L_G > 0$ and $q(\alpha) \ge 0$ for all $\alpha \in \mathbb{R}$.
  On a singleton $\mathrm{X}_1 = \{0\}$, however, $\|x_1 - y_1\| = 0$ for all
  $x_1, y_1 \in \mathrm{X}_1$, so Assumption C.1 does not force $\mu \le L_1$ (nor $L_G > 0$ when
  $L_1 = L_{12} = 0$).
- **Formal counterexample**: `exists_singleton_game_contractionSq_neg` (`Counterexamples.lean`)
  shows that on $\mathrm{X}_1 = \mathrm{X}_2 = \{0\} \subseteq \mathbb{R}$ with
  $J_1(x_1, x_2) = \frac{1}{2} x_1^2$, $\mathrm{BR}_2(x_1) = 0$, $\mu = 2$, $L_1 = 1$,
  $L_{12} = L_2 = 0$, and $\alpha = 1 \in (0, 4) = (0, 2m / L_G^2)$, all pointwise assumptions
  hold while $q(1) = 1 - 4 + 1 = -2 < 0$.
- **Formalization**: `le_ownGradLipschitz_of_nontrivial` (`LinearConvergence.lean`) proves
  $\mu \le L_1$ automatically from `X₁.Nontrivial`. Theorems 3 and 4 are proved both in constant
  form assuming $m \le L_G$ (`linear_convergence_of_margin_le`, `robust_inexact_of_margin_le`,
  covering singletons with $\mu \le L_1$ as well as nontrivial sets) and in geometric form
  assuming `X₁.Nontrivial` (`linear_convergence`, `robust_inexact`, requiring no additional
  inequality on $L_1$).

### 3. Inexact Reaction Codomain Supersets and Staged `v1` Benchmark (`root.tex:889–985, 1336–1368`)

- In `arXiv:2603.17058v1` (`root.tex:889`), $\widehat{\mathrm{BR}}_2 : \mathrm{X}_1 \to \mathrm{X}_2$
  is formalized verbatim by `robust_inexact` (`Robustness.lean`). In addition,
  `robust_inexact_superset` and `robust_inexact_superset_of_margin_le` extend Theorem 4 to any
  codomain superset $\widetilde{\mathrm{X}}_2 \supseteq \mathrm{X}_2$ whenever cross-gradient
  $L_{12}$-Lipschitzness holds on $\widetilde{\mathrm{X}}_2$, while `robust_inexact_univ` covers
  ambient cross-Lipschitz perturbations over the full space.
- `TugOfWarBenchmark.lean` instantiates the Section VI numerical benchmark from the staged
  `arXiv:2603.17058v1` manuscript (`root.tex:1336–1368`), with $N = 5$, $|u| \le 3$, and
  $(\Delta t, m, b) = (0.2, 1.0, 0.6)$.

## Source & Attribution

- **Title**: *Asymmetric Nash Seeking via Best Response Maps: Global Linear Convergence and Robustness to Inexact Reaction Models*
- **Author(s)**: Mahdis Rabbani, Navid Mojahed, and Shima Nazari
- **Copyright**: Copyright © 2026 Mahdis Rabbani, Navid Mojahed, and Shima Nazari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17058 (`arXiv:2603.17058v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized declarations live inside `namespace Papers.arxiv_2603_17058` and depend only on
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems
and zero open-conjecture hypotheses:

- **Problem Formulation & Regularity Conditions** (`Defs.lean`): decoupled feasible sets
  $\mathrm{X}_1 \times \mathrm{X}_2$, Player 1's best-response correspondence
  `player1BestResponse`, simultaneous-move Nash equilibrium `IsNashEquilibrium` (`Definition 1`),
  product best-response correspondence `jointBestResponse`, the eight regularity predicates
  corresponding to Assumptions A.1--A.3, B.1--B.4, and C.1, the uniform reaction-error predicate
  `IsUniformApproxBestResponseOn`, projected gradient--best response operators (`pgBrStep`,
  `pgBrIter₁`, `pgBrIter₂`), and first-order convex optimality and strong-convexity gradient
  monotonicity lemmas.
- **Equilibrium Existence & Uniqueness** (`ExistenceUniqueness.lean`): Weierstrass and Berge
  maximum regularity for `player1BestResponse`, closed-graph / upper-hemicontinuity bridges,
  **Theorem 1** (`exists_isNashEquilibrium`) via Kakutani's fixed-point theorem, implication bridges
  from Assumptions B.1--B.4 to Assumptions A.2--A.3, and **Theorem 2**
  (`existsUnique_isNashEquilibrium`, `existsUnique_isNashEquilibrium_singletonCorrespondence`)
  under the coupling dominance condition $\mu > L_{12} L_2$.
- **Algorithm & Global Linear Convergence** (`LinearConvergence.lean`): automatic derivation of
  $\mu \le L_1$ and $0 < m \le L_G$ on nontrivial feasible sets (`le_ownGradLipschitz_of_nontrivial`),
  $L_G$-Lipschitzness and $m$-strong monotonicity of the effective stop-gradient operator
  `effectiveGradOp`, contraction of `pgBrStep`, equivalence between fixed points of `pgBrStep` and
  Nash equilibria, and **Theorem 3** (`linear_convergence`, `linear_convergence_of_margin_le`).
- **Inexact Best Response & Robustness** (`Robustness.lean`): step perturbation bound
  $\|\widehat{T}(x_1) - T(x_1)\| \le \alpha L_{12} \varepsilon$, one-step error recursion,
  closed-form geometric-series envelope, boundedness-guarded `Filter.limsup` neighborhood bounds,
  **Theorem 4** (`robust_inexact`, `robust_inexact_of_margin_le`), arbitrary codomain-superset
  generalizations (`robust_inexact_superset`, `robust_inexact_superset_of_margin_le`), ambient
  cross-Lipschitz and additive-perturbation corollaries (`robust_inexact_univ`,
  `robust_inexact_add_const`), and linear convergence to the perturbed Nash equilibrium
  (`perturbed_game_linear_convergence`).
- **Tug-of-War Cart Dynamic Game & Concrete $N = 5$ Benchmark** (`TugOfWarExample.lean`,
  `TugOfWarBenchmark.lean`): analytical formalization of the Section VI discrete-time point-mass
  cart rollout, stacked quadratic-bilinear cost, box and $\ell_\infty$-ball feasible sets,
  saturating `Real.tanh` reaction map, first-order Taylor approximation with the
  $\sqrt{N}\,\varepsilon_{\mathrm{stage}}$ $\ell_2$ bound, and certified instantiation of Theorems
  1--4 on `EuclideanSpace ℝ (Fin 5)` for the paper's $N = 5$ parameter set. Empirical trajectory
  and parameter-sweep plots in Figures 1--2 (`inexact_combined.png`, `neighborhood.png`) are
  numerical illustrations outside theorem statements.
- **Boundary Examples & Sharpness** (`Counterexamples.lean`, `## Formalization Notes`): concrete interval and
  singleton games documenting the two contraction-factor boundary clarifications in `## Formalization Notes`
  ($\rho(\alpha) \in [0, 1)$ when $m = L_G$, and $q(\alpha) \ge 0$ via `X₁.Nontrivial` or
  $m \le L_G$), together with non-uniqueness at the boundary $\mu = L_{12} L_2$.

## Module Map

| Module | Source section | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2603_17058/Defs.lean` | Sections II--V (Problem 1, Definition 1, Assumptions A--C) | `player1BestResponse`, `IsNashEquilibrium`, `jointBestResponse`, `pgBrStep`, `pgBrIter₁`, `pgBrIter₂`, `contractionFactor` |
| `Papers/arxiv_2603_17058/ExistenceUniqueness.lean` | Section III (Theorems 1--2) | `exists_isNashEquilibrium`, `eq_of_isNashEquilibrium`, `existsUnique_isNashEquilibrium`, `existsUnique_isNashEquilibrium_singletonCorrespondence` |
| `Papers/arxiv_2603_17058/LinearConvergence.lean` | Section IV (Theorem 3) | `norm_effectiveGradOp_sub_le`, `isStronglyMonotoneOperatorOn_effectiveGradOp`, `pgBrStep_eq_self_iff_isNashEquilibrium`, `linear_convergence` |
| `Papers/arxiv_2603_17058/Robustness.lean` | Section V (Theorem 4) | `norm_pgBrStep_approx_sub_le`, `norm_pgBrIter₁_approx_sub_le`, `robust_inexact`, `robust_inexact_superset`, `robust_inexact_add_const`, `perturbed_game_linear_convergence` |
| `Papers/arxiv_2603_17058/TugOfWarExample.lean` | Section VI (general-$N$ cart model) | `cartState`, `tugOfWarCost`, `tugOfWarBR₂`, `tugOfWarApproxBR₂`, `norm_tugOfWarApproxBR₂_sub_le`, `isStronglyConvexDiffCostOn_boxControlSet_tugOfWarCost` |
| `Papers/arxiv_2603_17058/TugOfWarBenchmark.lean` | Section VI ($N = 5$ benchmark) | `benchmark_exists_isNashEquilibrium`, `benchmark_existsUnique_isNashEquilibrium`, `benchmark_linear_convergence`, `benchmark_joint_instantiation`, `benchmark_robust_inexact_taylor`, `benchmark_robust_inexact_add_const` |
| `Papers/arxiv_2603_17058/Counterexamples.lean` | Boundary notes & sharpness | `exists_nondegenerate_game_contractionFactor_eq_zero`, `exists_singleton_game_contractionSq_neg`, `not_existsUnique_isNashEquilibrium_boundaryNonuniqueCost` |
