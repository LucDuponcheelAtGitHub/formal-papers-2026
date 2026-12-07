# Traffic Flow Reconstruction from Limited Collected Data (`arXiv:2602.11336`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Faithful Lean 4 formalization of Nail Baloul, Amaury Hayat, Thibault Liard, and Pierre Lissy,
*"Traffic Flow Reconstruction from Limited Collected Data"* (`arXiv:2602.11336`, `arXiv:2602.11336v1`
submitted 2026-02-11), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies identified in the compiled LaTeX source
`article.tex` (`arXiv:2602.11336`, version `arXiv:2602.11336v1`)
during formalization, together with Lean-verified counterexamples and the faithful repairs
implemented in `Papers.arxiv_2602_11336`.

---

### 1. Missing Superdiagonal Entry `(0, 1)` in Interaction Matrix (9)

- **Source location**: `article.tex` (`arXiv:2602.11336v1`),
  Section 4.1, Equations (9) and (12).
- **Source statement**: In (9), the matrix `W_{\alpha^N} \in \mathbb{R}^{n \times n}` has
  diagonal entries `-N / (\alpha_i^N L)` and off-diagonal superdiagonal entries
  `(W_{\alpha^N})_{i, i+1} = N / (\alpha_i^N L)` defined only for `i = 1, \dots, n - 2` (using
  `0`-based vehicle indexing `x_0, \dots, x_n`), omitting the `(0, 1)` entry.
- **Note**: Because row `0` of the literal matrix lacks the `x_1` coupling term
  `N / (\alpha_0^N L) \cdot x_1`, the matrix ODE (12) with the literal matrix assigns row
  `0` the equation `\dot{x}_0 = V((-N / (\alpha_0^N L)) x_0)` instead of
  `v(\alpha_0^N L / (N (x_1 - x_0)))`, breaking equivalence with the probe ODE (3) for all
  `n \ge 2`.
- **Lean counterexample**: `Papers.arxiv_2602_11336.rawInteractionMatrix_ode_not_equiv` and
  `Papers.arxiv_2602_11336.rawInteractionMatrix_probeTraj_not_equiv_Ioc` in
  [`LearningOptimization.lean`](Papers/arxiv_2602_11336/LearningOptimization.lean) exhibit an explicit `n = 2`, `N = 2`,
  `L = 1`, `α = ![1, 1]`, `x₀ = ![1, 2, 3]`, `v(r) = 1 - r`, `v_{\max} = 1` trajectory
  satisfying (3) that fails the literal `rawInteractionMatrix` ODE on `(0, 1]`
  (explicitly at `t = 0` and on a neighborhood `(0, \delta) \subseteq (0, 1]`).
- **Formalization**: `interactionMatrix` extends the superdiagonal rule to `i = 0, \dots, n - 2`
  (every `i` with `i + 1 < n`), restoring the exact equivalence
  `isProbeFtLSolutionOn_iff_matrixODE`.

---

### 2. Unboundedness of Non-Strict Atomization Set (15) at `i = n - 1`

- **Source location**: `article.tex` (`arXiv:2602.11336v1`),
  Section 5, Equation (15).
- **Source statement**: For `i = 0, \dots, n - 1`, (15) defines
  `\bar{x}_{i+1} = \sup \{x \in \mathbb{R} : \int_{\bar{x}_i}^x \bar{\rho}(y)\, dy \le \alpha_i L / N\}`.
- **Note**: For a compactly supported nonnegative initial density `\bar{\rho}` vanishing
  outside `[a, b]` with total mass `\int_a^b \bar{\rho} = L` and `\sum_{j=0}^{n-1} \alpha_j = N`,
  at `i = n - 1` every `x \ge b` satisfies
  `\int_{\bar{x}_{n-1}}^x \bar{\rho}(y)\, dy = \int_{\bar{x}_{n-1}}^b \bar{\rho}(y)\, dy \le \alpha_{n-1} L / N`,
  so the set contains `[b, \infty)` and fails to be bounded above in `\mathbb{R}`.
- **Lean counterexample**: `Papers.arxiv_2602_11336.rawAtomizationSet_not_bddAbove_of_mass_le`
  and the concrete instance `Papers.arxiv_2602_11336.rawAtomizationSet_not_bddAbove_witness` (on
  `\bar{\rho} = \mathbf{1}_{[1, 2]}`, `N = 2`, `n = 2`, `L = 1`, `\alpha = ![1, 1]`) in
  [`Convergence.lean`](Papers/arxiv_2602_11336/Convergence.lean) prove `[2, \infty) \subseteq rawAtomizationSet` and
  `\neg BddAbove rawAtomizationSet` at step `i = 1`.
- **Formalization**: `atomizationPts` replaces non-strict `\le` with strict `<` on
  `[\bar{x}_i, b]` (matching the unbounded strict `<` supremum via `atomizationPts_succ_eq_sSup`),
  which is bounded above by `b`, strictly increasing (`strictMono_atomizationPts`), and preserves
  exact cell mass (`integral_atomizationPts_eq`).

---

### 3. Formalization Notes on Index Typos and Regularity

- **Summation upper limit in (8)** (`article.tex`, `arXiv:2602.11336v1`, Section 3.3):
  The piecewise constant Eulerian density (8) writes `\sum_{i=0}^{N-1}` instead of
  `\sum_{i=0}^{n-1}` over the `n` probe segments; `eulerianDensity` sums over `i : Fin n`
  consistently with the `n + 1` probe vehicle positions `x_0, \dots, x_n`.
- **Sequence index in Proposition 5.1** (`article.tex`, `arXiv:2602.11336v1`,
  Section 5, with growth assumption (17)): Proposition 5.1 writes `(\rho^N(0))_{n \in \mathbb{N}}`
  with subscript `n` rather than `N`; `proposition_alpha_assumpt_wasserstein_init` takes the limit
  as `N \to \infty` (`atTop` in `N`, noting that `\sum_{i=0}^{n(N)-1} \alpha_i^N = N` with
  `\alpha_i^N > 0`, `n(N) > 0` applies for `N \ge 1`).
- **Greenshields cutoff at `\rho = \rho_{\max}`** (`article.tex`, `arXiv:2602.11336v1`, Section 6):
  The literal formula `v(\rho) = v_{\max} \max\{1 - \rho / \rho_{\max}, 0\}` is not differentiable
  at `\rho = \rho_{\max}` (`not_differentiableAt_greenshieldsVelocity_rhoMax`), whereas the smooth
  affine extension `greenshieldsVelocitySmooth(\rho) = v_{\max}(1 - \rho / \rho_{\max})` is
  globally `C^1(\mathbb{R})` (`isVelocityAdmissible_greenshieldsVelocitySmooth`), agrees with
  `greenshieldsVelocity` on `[0, \rho_{\max}]` (`greenshieldsVelocity_eq_on_Icc`), and coincides on
  all trajectories whose initial densities lie in `[0, \rho_{\max}]` (such as both Section 6
  profiles, bounded above by `0.9 \rho_{\max}`) by Lemma 3.1.

## Source & Attribution

- **Title**: *Traffic Flow Reconstruction from Limited Collected Data*
- **Author(s)**: Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy
- **Copyright**: Copyright © 2026 Nail Baloul, Amaury Hayat, Thibault Liard, Pierre Lissy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.11336 (`arXiv:2602.11336`, `arXiv:2602.11336v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Covers all formalizable mathematical definitions, equations, lemmas,
  propositions, convergence statements, and Section 6 profile specifications in the compiled text
  of `article.tex` (`arXiv:2602.11336`, version `v1`, lines 1–1150 up
  to `\end{document}`). Experimental training benchmarks and empirical MSE/RE tables from Section 6
  are non-theorematic numerical outputs and are excluded; Section 6's exact velocity profile and
  initial density profiles (`greenshieldsVelocity`, `greenshieldsVelocitySmooth`,
  `stopAndGoInitDensity`, `shockInitDensity`) are formalized and instantiated in the joint
  convergence witness `paper_convergence_nondegenerate_witness`.
- **Discrepancies documented**: Two substantive compiled-source discrepancies (Equation (9) missing
  row `i = 0` superdiagonal entry and Equation (15) unboundedness at `i = n - 1` under non-strict
  `≤`) and two minor index-notation typos (Equation (8) upper limit `N - 1` vs `n - 1` and
  Proposition 5.1 sequence subscript `n` vs `N`) are documented with explicit Lean counterexamples
  and repairs in `## Formalization Notes`.

## Module Overview

### Shared `PaperLib` Foundations

- [`PaperLib/Analysis/PDE/FollowTheLeader/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FollowTheLeader/Basic.lean):
  Admissible Follow-the-Leader (FtL) velocity profiles, global `C¹(ℝ)` tangent extension, weighted
  FtL ODE well-posedness and uniqueness via `TauCeti.flowOfLipschitz` and Grönwall estimates,
  discrete maximum principle, and discrete/Eulerian traffic densities.
- [`PaperLib/Analysis/PDE/FollowTheLeader/Variation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FollowTheLeader/Variation.lean):
  Exact identification of `eVariationOn` of the Eulerian step density with discrete total
  variation, the total variation diminishing (TVD) property, cell-average variation control, and
  global `L¹(ℝ)` time-Lipschitz regularity.
- [`PaperLib/Analysis/PDE/FollowTheLeader/Wasserstein.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FollowTheLeader/Wasserstein.lean):
  Cumulative distribution functions, rescaled `1`-Wasserstein distance `wassersteinL1Dist`, scaling
  identification with `TauCeti.wassersteinEDist 1`, `O(max_i w_i)` initialization bounds, and
  recursive strict quantile atomization (`strictAtomizationPts`).
- [`PaperLib/Analysis/PDE/FollowTheLeader/DiscreteKruzkov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FollowTheLeader/DiscreteKruzkov.lean):
  Joint space-time measurability, `BV` comparison on bounded domains, smooth entropy-flux
  regularization, and the discrete Kružkov entropy inequality with `O(max_i w_i)` error.
- [`PaperLib/Analysis/PDE/FollowTheLeader/Convergence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/PDE/FollowTheLeader/Convergence.lean):
  Helly compactness and Cantor diagonalization across `ℚ_{≥ 0}`, Kružkov solution verification and
  uniqueness, and full-sequence convergence in `C([0, T]; L¹(ℝ))`, `L¹(ℝ)`, `W_{L,1}`, and
  `L¹_loc((0, ∞) × ℝ)`.

### Paper Modules (`Papers.arxiv_2602_11336`)

- [`Papers/arxiv_2602_11336/MicroscopicModel.lean`](Papers/arxiv_2602_11336/MicroscopicModel.lean):
  Sections 2–3 — microscopic FtL (1), macroscopic LWR (2), parametrized probe ODE
  (3), feasible set (4)/(5), velocity admissibility `(v1)`–`(v3)`, global well-posedness,
  Lemma 3.1, and discrete / Eulerian densities (7)/(8).
- [`Papers/arxiv_2602_11336/LearningOptimization.lean`](Papers/arxiv_2602_11336/LearningOptimization.lean):
  Section 4 — leader motion (unnumbered display in Section 4.1), literal vs repaired interaction
  matrix (9), forcing vector (10), inverse velocity (11), matrix ODE equivalence (12),
  compactness and continuity of the optimization objective (13) with minimizer existence,
  ResNet rollout (Figure 1), training loss, right-limit test ODE (14), and testing loss.
- [`Papers/arxiv_2602_11336/Convergence.lean`](Papers/arxiv_2602_11336/Convergence.lean):
  Sections 5–6 — literal vs strict quantile atomization (15), rescaled `1`-Wasserstein
  distance (16), Proposition 5.1 (assumption (17)), `C N log(N)⁻¹` growth remark (Remark 5.2),
  full-sequence LWR convergence generalizing Di Francesco–Rosini Theorem 3, Greenshields velocity,
  stop-and-go and shock profiles, and joint convergence witness.
- [`Papers/arxiv_2602_11336.lean`](Papers/arxiv_2602_11336/):
  Root umbrella module importing all three paper submodules.
