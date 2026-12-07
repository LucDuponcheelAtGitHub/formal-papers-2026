# Curvature-Independent Regret Bounds for Distributed Online Optimization on Hadamard Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2609.13646v1`, verified completely **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

None.

All definitions, auxiliary geometric inequalities, network error bounds, and main regret theorems in
Sections II and III of `paper.tex` (`arXiv:2609.13646v1`) hold
under the paper's standing assumptions (`[T] := {1, ..., T}` with `1 ≤ T`, nonempty compact
geodesically convex feasible set $\mathcal{X}$, symmetric doubly stochastic $W$ with
$\sigma_2(W) < 1$, and $L$-Lipschitz losses with $L \ge 0$ on the $r$-thickening $\mathcal{X}_r$
for $r > 0$).

## Source & Attribution

- **Title**: *Curvature-Independent Regret Bounds for Distributed Online Optimization on Hadamard Manifolds*
- **Author(s)**: Zhanyuan Cai, Emre Sahinoglu, Shahin Shahrampour
- **Copyright**: Copyright © 2026 Zhanyuan Cai, Emre Sahinoglu, Shahin Shahrampour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13646 (`arXiv:2609.13646v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, assumption, algorithm specification, auxiliary lemma, and regret
theorem in Sections II and III of `paper.tex` (`arXiv:2609.13646v1`)
is proved faithfully in Lean 4 under standard Lean axioms. Section IV (,
Figures 1–2, empirical experiments on WordNet hyperbolic embeddings) consists of numerical
experiments rather than mathematical theorems and lies outside the formal scope.

Reusable Hadamard manifold geometry and horospherical optimization foundations are established
from `Mathlib` and `TauCeti` under standard Lean axioms in three supporting `PaperLib` modules:

- `PaperLib.Geometry.Riemannian.HadamardManifold`: `RiemannianGeometry.IsHadamardManifold`,
  Cartan–Hadamard global exponential diffeomorphism and covering map theorems, $\mathrm{CAT}(0)$
  comparison (`toIsCATZeroSpace`) and cosine/hinge inequality, scaled Busemann functions
  (`scaledBusemann`), $\mathrm{CAT}(0)$ Stewart inequality (`TauCeti.IsCATZeroSpace.stewart_ineq`),
  and the three-point Busemann inequality (`dist_sq_le_add_two_scaledBusemann`).
- `PaperLib.Geometry.Riemannian.GeodesicConvexity`: geodesic segment characterization
  (`isGeodesicSegment_minGeodesic`) and automatic local Lipschitzness and continuity of finite-valued
  geodesically convex functions on Hadamard manifolds (`locallyLipschitz_of_geodesicallyConvex`,
  `continuous_of_geodesicallyConvex`).
- `PaperLib.Optimization.FirstOrder.HorosphericalConvexity`: horospherical and $\mu$-strongly
  horospherical subdifferentials (`horosphericalSubdifferential`,
  `strongHorosphericalSubdifferential`), subdifferential inclusion and Lipschitz subgradient norm
  bounds, weighted Fréchet means on Hadamard manifolds, convex-hull containment, first-order
  optimality, Sturm's Jensen inequality (`le_sum_mul_of_geodesicallyConvex`, unconditional on
  continuity via `continuous_of_geodesicallyConvex`), and Chen–Sun Fréchet-variance contraction
  (`frechetVariance_weightedFrechetMean_le_sq_mul`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2609_13646` | Root export module re-exporting the paper modules. |
| `Papers.arxiv_2609_13646.ProblemSetup` | `globalLoss`, `staticRegret`, `IsBestFixedDecision`, standing assumptions (`FeasibleSetAssumptions`, `NetworkAssumptions`, `LocalLossAssumptions`), `metricProj`, `IsDROGDRun`, constrained/unconstrained consensus equivalence, and iterate bounds. |
| `Papers.arxiv_2609_13646.NetworkError` | Regret decomposition `staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm`, curvature-independent network error bound `network_error_dist_bound`, and objective bound `networkErrorTerm_le`. |
| `Papers.arxiv_2609_13646.MainResults` | `consensus_sum_dist_sq_le`, D-ROGD run existence, `regret_hconvex` ($O(\sqrt{T})$), `regret_strongly_hconvex` ($O(\mu^{-1} \log T)$), complete-graph specializations ($\sigma_2(W) = 0$), and concrete $2$-agent non-vacuity witnesses (`joint_nonvacuity_witness_hconvex`, `joint_nonvacuity_witness_strongly_hconvex`). |

## Source Correspondence

| Compiled Source Item | Lean Declaration(s) |
|:--- |:--- |
| Sec. II-A-1, Eq. (`eq:reg-hconv`) | `globalLoss`, `staticRegret`, `IsBestFixedDecision`, `exists_isBestFixedDecision` |
| Def. 2.1 (`def:hconvex`) | `Optimization.horosphericalSubdifferential`, `Optimization.IsHorosphericallyConvex` |
| Def. 2.2 (`def:stronghconvex`) | `Optimization.strongHorosphericalSubdifferential`, `Optimization.IsStronglyHorosphericallyConvex` |
| Assumption 2.3 (`as:min`) | `FeasibleSetAssumptions`, `metricProj` |
| Assumption 2.4 (`as:network`) | `NetworkAssumptions`, `NetworkAssumptions.sigmaTwo` |
| Assumption 2.5 (`as:losses`) | `thickeningSet`, `LocalLossAssumptions`, `Optimization.norm_le_of_mem_horosphericalSubdifferential_of_lipschitzOn` |
| Lemma 2.6 (`lem:threepoint`) | `RiemannianGeometry.IsHadamardManifold.dist_sq_le_add_two_scaledBusemann` |
| Lemma 2.7 (`lem:stewart`) | `TauCeti.IsCATZeroSpace.stewart_ineq` |
| Lemma 2.8 (`lem:jensen`) | `Optimization.le_sum_mul_of_geodesicallyConvex` |
| Lemma 2.9 (`lem:contraction`) | `Optimization.frechetVariance_weightedFrechetMean_le_sq_mul` |
| Algorithm 1 (`alg:drogd`) | `IsDROGDRun`, `exists_isDROGDRun_of_isHorosphericallyConvex`, `exists_isDROGDRun_of_isStronglyHorosphericallyConvex` |
| Eq. (`eq:decomp`) | `staticRegret_eq_networkErrorTerm_add_optimizationErrorTerm` |
| Lemma 3.1 (`lem:neterror`), Eq. (`eq:term1`) | `network_error_dist_bound`, `networkErrorTerm_le` |
| Theorem 3.2 (`thm:hconvex`) | `regret_hconvex`, `regret_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_hconvex` |
| Theorem 3.3 (`thm:stronghconvex`) | `regret_strongly_hconvex`, `regret_strongly_hconvex_of_isBestFixedDecision`, `exists_drogd_regret_strongly_hconvex` |
| Remark 3.4 (`rem:curv`) | `regret_hconvex_of_sigmaTwo_eq_zero`, `regret_strongly_hconvex_of_sigmaTwo_eq_zero` |
