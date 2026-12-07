# Formalization of *Learning piecewise-smooth dynamical systems* (`arXiv:2608.19785`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, theorems,
propositions, lemmas, remarks, benchmark dynamical system models, and constructive neural-network
approximation proofs from Davide Murari, Erik Jansson, Chris Budd OBE, and Carola-Bibiane Schönlieb,
*Learning piecewise-smooth dynamical systems* (`arXiv:2608.19785v1`, dated `2026-08-20`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All compiled theorem, proposition, lemma, and corollary statements of `arXiv:2608.19785` (dated
`2026-08-20`) match their formalized versions verbatim, with one local proof-step discrepancy in
Section 4.1.

### 1. Section 4.1 Proof-Step Discrepancy (`mainArxiv.tex:599`)

- **Source location**: `mainArxiv.tex:599` (`arXiv:2608.19785`,
  dated `2026-08-20`), inside the proof of the Proposition in Section 4.1 (*Analysis of geometry
  learning*).
- **Note**: Line 599 states
  $$\mu_1 = \mu_2 + \sum_{k : t_{j+k} > \tau} c_k \bigl[\kappa e (t_{j+k} - \tau) + \varrho_k\bigr]
    = \kappa e R + \sum_{k : t_{j+k} > \tau} c_k \varrho_k,$$
  where the first equality is exact, whereas the second equality omits the smooth-trajectory
  curvature expectation term $\mu_2 = \sum_{k=-r}^{r+1} c_k x^-(t_{j+k})$. Whenever $x^-$ has
  nonzero acceleration ($M > 0$), $\mu_2$ does not generally vanish. Note that the proposition
  statement itself (`Papers.arxiv_2608_19785.detectability_proposition` in
  [`Detectability.lean`](Papers/arxiv_2608_19785/Detectability.lean)) remains valid as stated because its first conclusion
  asserts $\mu_1 - \mu_2 = \kappa R e + \varrho$, and its lower bound subtracts both
  $\beta \ge \Vert\mu_2\Vert_2$ and $\alpha \ge \Vert\varrho\Vert_2$.
- **Lean counterexample**:
  [`Papers.arxiv_2608_19785.erratum_line599_counterexample`](Papers/arxiv_2608_19785/Detectability.lean) instantiates all
  standing and proposition hypotheses on the 2D transversal-crossing system $d = 2$,
  $\Sigma = \{x_0 = 0\}$, $r = 1$, $h = 1$, $t_0 = \tau = 0$, $j = 0$, $e_0 = (1, 0)$,
  central-difference weights $w = \mathrm{centralDiffWeights}\ 1$,
  $x^-(t) = \bigl(2t + \tfrac{t^2}{1+t^2}\bigr) e_0$, and
  $x^+(t) = \bigl(3t + \tfrac{t^2}{1+t^2}\bigr) e_0$ (with $M = 6$, $\kappa = 1$, $\varrho_k = 0$
  identically, $s(x^-(t)) < 0$ for all $t < 0$, $s(x^+(t)) > 0$ for all $t > 0$, and transversal
  crossing at $\tau = 0$), proving:
  - $\mu_2 = \tfrac{2}{5} e_0 \neq 0$,
  - $R = \tfrac{1}{2}$,
  - $\mu_1 = \tfrac{9}{10} e_0 \neq \tfrac{1}{2} e_0 = (1 \cdot R) e_0 + \sum_{t_k > 0} c_k \varrho_k$.
- **Exact amended identity**:
  [`Papers.arxiv_2608_19785.detectability_mu1_identity_repair`](Papers/arxiv_2608_19785/Detectability.lean) proves the
  retained identity
  $$\mu_1 = \mu_2 + (\kappa R) e + \sum_{k : t_{j+k} > \tau} c_k \varrho_k$$
  under the full hypotheses, and
  [`Papers.arxiv_2608_19785.detectability_proposition`](Papers/arxiv_2608_19785/Detectability.lean) derives the
  proposition's conclusions from this exact decomposition together with
  $\Vert\mu_2\Vert_2 \le \beta$.

## Source & Attribution

- **Title**: *Learning piecewise-smooth dynamical systems*
- **Authors / Creators**: Davide Murari, Erik Jansson, Chris Budd OBE, and Carola-Bibiane Schönlieb
- **Source**: [https://arxiv.org/abs/2608.19785](https://arxiv.org/abs/2608.19785)
  (`arXiv:2608.19785`, dated `2026-08-20`)
- **Copyright**: Copyright © 2026 the authors, retained under the source license (see
  `SOURCE_LICENSE.txt`).
- **Source License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties or representations of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2608_19785.lean`,
  `Papers/arxiv_2608_19785/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and verifying the mathematical content of the source archive into
  machine-checked Lean 4 proofs.
- **Non-Endorsement Notice**: Neither the original authors nor their institutions endorse this
  formalization or any downstream use of it.

## Scope

- **Formalized coverage**: All mathematical frameworks, theorems, propositions, lemmas, remarks,
  hyperplane error metrics, and analytic properties of the benchmark systems across Sections 2,
  3.1–3.3, 4.1, 4.2, and 5 and Appendices A, B, and D (hyperplane event projection) are formalized
  inside `namespace Papers.arxiv_2608_19785`.
- **Out of formal scope**: Procedural geometry-recovery/RANSAC algorithms (Algorithms 1–2 in
  Section 3.2 and Appendix A), empirical training loss functions (`eq:lossTraj`–`eq:lossFull` in
  Section 3.3), evaluation diagnostics (`D_{h,k}` persistent-jump scores and RMSE metrics in
  Section 5.1), neural-network training runs, plots, tables, and numerical Filippov/RK2/RK4 solver
  simulations in Section 5 and Appendices C–E are not formalized.
- **Source discrepancies**: One proof-step discrepancy (the omitted smooth curvature term $\mu_2$
  in line 599 of the proof in Section 4.1) is documented with a compiling counterexample and exact
  amended identity in `## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2608_19785.lean`](Papers/arxiv_2608_19785/) | All | Top-level umbrella re-export |
| [`PiecewiseSystems.lean`](Papers/arxiv_2608_19785/PiecewiseSystems.lean) | Sec. 2, 3.3, 5.1, App. D | `AffineHyperplane`, angle/offset error metrics, `projectToHyperplane`, `tangentProj`, `PolyhedralPartition`, `IsPartitionCover`, `HyperplaneSwitching`, Filippov crossing/attracting/escaping regimes and sliding field |
| [`Benchmarks.lean`](Papers/arxiv_2608_19785/Benchmarks.lean) | Sec. 2, 5 | Concrete benchmark dynamical systems and regime/partition witnesses: Figure 3 toy Filippov system, Benchmark A piecewise-linear oscillator, Benchmark B dry-friction oscillator, Benchmark C PP04 ice-age climate model |
| [`VelocityEstimators.lean`](Papers/arxiv_2608_19785/VelocityEstimators.lean) | Sec. 3.1–3.2, 4.1 | `linearVelocityEstimate`, `centralDiffWeights`, `savgolDegreeOneWeights`, Cauchy–Schwarz noise floor, `velocityJumpEstimate`, `nonidentifiableField`, multivariate Gaussian linear-combination and expected-norm bounds (`hasLaw_eval_sub_gaussianReal`) |
| [`Detectability.lean`](Papers/arxiv_2608_19785/Detectability.lean) | Sec. 4.1, App. A | `detectability_proposition`, `transversalCrossingWitness_detectable` (over explicit `Measure.infinitePi` i.i.d. Gaussian space), `erratum_line599_counterexample`, `detectability_mu1_identity_repair`, Appendix A RANSAC hypergeometric sampling and iteration bound `ransacSuccessProb_ge_iff` |
| [`GeometryPreservingNetwork.lean`](Papers/arxiv_2608_19785/GeometryPreservingNetwork.lean) | Sec. 4.2, App. B | `closure_basic_jumpANN`, `closure_basic_reluANN`, `stackedMargin`, `switchingCode`, `switchingSet`, `cellIndicatorANN`, `exactCellIndicatorANN`, `IsGeomPreserving` (`F_P^d`), `isGeomPreserving_continuousOn`, `geomPreservingSubmodule`, `fourierTimeFeatures`, `fourierFeatureMap_continuousOn` |
| [`UniversalApprox.lean`](Papers/arxiv_2608_19785/UniversalApprox.lean) | Sec. 4.2, 5.3, App. B | `exists_ann_relu_gating`, `exists_geomPreserving_approx`, `exists_geomPreserving_piecewiseAffine` (exact on all of `Ω × ℝ` under `IsPartitionCover`), `exists_geomPreserving_piecewiseAffine_off_switchingSet`, `benchmarkASwitchingCode`, `benchmarkA_approx_witness`, `benchmarkA_piecewiseAffine_witness`, `pp04_approx_witness` |

## Building & Checking

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2608_19785'
lake exe axioms --module 'Papers.arxiv_2608_19785'
```
