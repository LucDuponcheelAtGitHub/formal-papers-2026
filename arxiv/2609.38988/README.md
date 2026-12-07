# Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Pratibha Bhandari and Soumyendu Raha, *Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow* (`arXiv:2609.38988v1`, arXiv math.DS, 2026), under `namespace Papers.arxiv_2609_38988`.

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:2609.38988v1`).

### 1. Section 4.4 Spectrum Indexing & Decay Rate (`main.tex`, lines 470–491)

#### Source location & statement

In Section 4.4 (*Intrinsic Stability of the Edge Heat Equation*, `main.tex` lines 470–491 of `arXiv:2609.38988v1`), the eigenvalues of the weighted edge Laplacian $L$ are written in ascending order as
$$0 = \lambda_1 \le \lambda_2 \le \cdots \le \lambda_{|E|}$$
(line 472), and the Theorem (line 481) states that every solution $u$ of $\partial_t u = -Lu$ lying in $\ker(L)^\perp$ satisfies
$$\|u(t)\|_2 \le e^{-\lambda_2 t}\,\|u(0)\|_2,$$
where $\lambda_2$ is described as "the smallest positive eigenvalue of $L$."

#### Note

Under the paper's standing assumptions ($G = (V, E)$ finite oriented simple graph, $W_v \succ 0$, $W_e \succ 0$), the operator $L$ is self-adjoint and positive semidefinite, and its kernel dimension is $\dim \ker(L) = |E| - |V| + c(G)$, where $c(G)$ is the number of connected components (`finrank_ker_edgeLaplacianCLM_add` in [`EdgeLaplacian.lean`](Papers/arxiv_2609_38988/EdgeLaplacian.lean)). If $E = \emptyset$, $\ell_h^2(E) = \{0\}$ is zero-dimensional and $L$ has no eigenvalues; accordingly, our spectral-gap theorems make `[Nonempty G.edgeSet]` ($|E| \ge 1$) explicit (`minPosEigenvalue_pos`). When $2 \le |E|$, the second-smallest eigenvalue $\lambda_2$ of $L$ coincides with the smallest strictly positive eigenvalue $\lambda_+(L) := \min(\mathrm{spec}(L) \cap (0, \infty))$ (with $\lambda_1 = 0$) **if and only if** $\dim \ker(L) = 1$ (`secondSmallestEigenvalue_eq_minPosEigenvalue_iff`):

1. **Acyclic graphs ($\dim \ker(L) = 0$)**: When $G$ is a tree (or forest) with $|E| \ge 2$, $\ker(L) = \{0\}$ (`ker_edgeLaplacianCLM_eq_bot_of_isAcyclic`), so $0$ is not an eigenvalue of $L$ ($0 < \lambda_1$) and $\lambda_2$ is the *second* smallest positive eigenvalue rather than the smallest. Whenever $\lambda_1 < \lambda_2$, any eigenmode $u_0 \in \ker(L)^\perp = \mathbb{R}^{|E|}$ with $L u_0 = \lambda_1 u_0$ yields the solution $u(t) = e^{-\lambda_1 t} u_0$, which satisfies $e^{-\lambda_2 t}\|u(0)\|_2 < \|u(t)\|_2$ for all $t > 0$.
2. **Graphs with higher cycle rank ($\dim \ker(L) \ge 2$)**: When $|E| - |V| + c(G) \ge 2$, $0$ has multiplicity at least $2$, so $\lambda_1 = \lambda_2 = 0$; the bound $e^{-\lambda_2 t}\|u(0)\|_2$ reduces to mere non-expansion $\|u(t)\|_2 \le \|u(0)\|_2$ rather than exponential decay on $\ker(L)^\perp$.

#### Lean counterexamples on genuine carriers

Both regimes are verified in [`EdgeHeatStability.lean`](Papers/arxiv_2609_38988/EdgeHeatStability.lean) on finite connected simple graphs satisfying all standing assumptions ($W_v \equiv 1 \succ 0$, $W_e \equiv 1 \succ 0$, arbitrary orientation):

- **Acyclic counterexample (`P₃`)** — `Papers.arxiv_2609_38988.pathThree_counterexample_errata` (using `pathThree_unit_spectrum`): on `SimpleGraph.pathGraph 3` (connected, $|E| = 2$, unit weights), $\ker(L) = \bot$, the eigenvalues are $\lambda_1 = 1 \ne 0$ and $\lambda_2 = 3$, and the explicit trajectory $u(t) = e^{-t} u_0$ in $\ker(L)^\perp$ satisfies $\|u(0)\| = 1$ and $e^{-3t} \|u(0)\| < \|u(t)\|$ for every $t > 0$.
- **Multi-cycle counterexample (`K₄`)** — `Papers.arxiv_2609_38988.kFour_counterexample_errata`: on `⊤ : SimpleGraph (Fin 4)` (connected, $|E| = 6$, unit weights), $\dim \ker(L) = 3$, so the lowest three eigenvalues satisfy $\lambda_1 = \lambda_2 = \lambda_3 = 0$ while the smallest positive eigenvalue `minPosEigenvalue` is strictly positive.

#### Amended statement

Replacing $\lambda_2$ by the true smallest strictly positive eigenvalue
$$\lambda_+(L) = \inf\{\lambda > 0 \mid \lambda \in \mathrm{spec}(L)\}$$
(`minPosEigenvalue G o wV wE` in [`EdgeHeatStability.lean`](Papers/arxiv_2609_38988/EdgeHeatStability.lean), proved strictly positive for every graph with `[Nonempty G.edgeSet]` and positive weights in `minPosEigenvalue_pos`), the exponential stability estimate holds unconditionally on $\ker(L)^\perp$:

- `Papers.arxiv_2609_38988.norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt` (for every classical solution $u$ of $u'(t) = -L u(t)$ with $u(0) \in \ker(L)^\perp$),
- `Papers.arxiv_2609_38988.norm_semigroup_le_exp_neg_minPosEigenvalue` (for every orbit of `edgeLaplacianContractionSemigroup`), and
- `Papers.arxiv_2609_38988.norm_le_exp_neg_secondSmallestEigenvalue_of_finrank_ker_eq_one` (the literal $\lambda_2$ bound whenever $2 \le |E|$ and $\dim\ker(L) = 1$, via `secondSmallestEigenvalue_eq_minPosEigenvalue_iff`).

## Source & Attribution

- **Title**: *Community Detection using the Edge Laplacian Dynamics vis-a-vis Ricci Flow*
- **Author(s)**: Pratibha Bhandari, Soumyendu Raha
- **Copyright**: Copyright © 2026 Pratibha Bhandari, Soumyendu Raha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.38988v1 (`arXiv:2609.38988v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**:
  - Weighted discrete graph calculus (`vertexInner`, `edgeWeightInner`, `discreteGrad`, `discreteDiv`, `discreteLaplacian`), Green's/Dirichlet energy identity, matrix representation $\Delta = A^{-1}(D - W)$, and unit-weight bridges (Section 2.1.4).
  - Unweighted and general metric-space / variable-distance $(\beta, q)$-lazy random walk measures, Ollivier–Ricci curvature $\kappa_{xy}$ and $\kappa^{\beta,q}(x,y)$, $\beta = 0$ and $\beta = 1$ reductions, guarded curvature bounds, non-unit $q$-dependence witness, and discrete Ricci flow updates (Section 2.2).
  - Weighted Forman–Ricci curvature $\mathcal{F}(e)$ and its unweighted specialization (Section 2.3).
  - Hodge $1$-Laplacian $L_1 = B_1^\top B_1 + B_2 B_2^\top$, self-adjointness, positivity, quadratic form, kernel $\ker(B_1) \cap \ker(B_2^\top)$, $T = \emptyset$ reduction, and simplicial Hodge bridge (Section 4.1).
  - Oriented edge–vertex incidence matrix $M$ with $M^\top M = L_{\mathrm{graph}}$, weighted edge Laplacian $L = \mathrm{diag}(W_e)^{-1/2} M \, \mathrm{diag}(W_v) \, M^\top \mathrm{diag}(W_e)^{-1/2}$, unit-weight identity $L = M M^\top$, self-adjointness, positive semidefiniteness, dissipativity of $-L$, kernel identity $\ker(L) = \mathrm{diag}(W_e)^{1/2} \ker(M^\top)$, first Betti formula $\dim\ker(L) + |V| = |E| + c(G)$, and strict positive definiteness on forests (Sections 4.2–4.3).
  - Contraction $C_0$-semigroup generated by $-L$, $\ker(L)^\perp$-invariance, repaired exponential stability bound $\|u(t)\|_2 \le e^{-\lambda_+(L) t} \|u(0)\|_2$ under `[Nonempty G.edgeSet]` using the true smallest positive eigenvalue `minPosEigenvalue` (together with `secondSmallestEigenvalue_eq_minPosEigenvalue_iff` and `norm_le_exp_neg_secondSmallestEigenvalue_of_finrank_ker_eq_one` for $\dim\ker(L) = 1$, and compiling `P₃` and `K₄` counterexamples to the raw $\lambda_2$ indexing in `## Formalization Notes`), and a curvature-free stability witness exhibiting negative Ollivier–Ricci curvature together with positive spectral gap (Section 4.4).
  - Deterministic components of Algorithm 1 (`algoInitInvEdgeWeights`, `algoInitPerturbation`, explicit Euler step `eulerStepCLM` with operator-norm contractivity $\|I - hL\| \le 1$ for $0 < h < 2 / \lambda_{\max}(L)$, weight updates, normalization, and edge thresholding `thresholdGraph`) and the Adjusted Rand Index (`adjustedRandIndex`, symmetry, and agreement identity) (Algorithm 1 & Section 5).
- **Outside formal scope**:
  - Informal smooth Riemannian-manifold background motivation in Sections 2.1.1–2.1.3.
  - The randomized greedy Louvain modularity-optimization procedure invoked inside Algorithm 1.
  - Empirical experiments, benchmark tables, and histograms on Karate Club, Football, Polblog, Email-EU core, and Stochastic Block Model networks in Section 5.
  - Informal figures and illustrations referenced in `main.tex` (the formalization covers the compiled mathematical text before `\end{document}`, excluding commented-out blocks).

## Module & Section Mapping

| Source Section (`main.tex`) | Module | Key Declarations (`Papers.arxiv_2609_38988.*`) |
|:--- |:--- |:--- |
| §2.1.4 Discrete calculus | [`DiscreteCalculusAndCurvature.lean`](Papers/arxiv_2609_38988/DiscreteCalculusAndCurvature.lean) | `vertexInner`, `edgeWeightInner`, `discreteGrad`, `discreteDiv`, `discreteLaplacian`, `dirichletEnergy_eq_vertexInner_discreteLaplacian`, `discreteLaplacian_matrix_mulVec` |
| §2.2 Unweighted $(\beta, q)$-lazy walk & Ricci flow | [`DiscreteCalculusAndCurvature.lean`](Papers/arxiv_2609_38988/DiscreteCalculusAndCurvature.lean) | `lazyWalkMeasure`, `isProbabilityMeasure_lazyWalkMeasure`, `generalizedOllivierRicci`, `generalizedOllivierRicci_bounds`, `ricciFlowUpdate` |
| §2.2 General metric-space & variable-distance $(\beta, q)$-lazy walk | [`MetricOllivierRicci.lean`](Papers/arxiv_2609_38988/MetricOllivierRicci.lean) | `metricOllivierRicci`, `metricOllivierRicci_comm`, `metricLazyWalkMeasure`, `metricGeneralizedOllivierRicci`, `metricGeneralizedOllivierRicci_bounds`, `witness_metricLazyWalk_q_dependent` |
| §2.3 Forman–Ricci curvature | [`DiscreteCalculusAndCurvature.lean`](Papers/arxiv_2609_38988/DiscreteCalculusAndCurvature.lean) | `weightedFormanRicci`, `weightedFormanRicci_eq_of_pos`, `weightedFormanRicci_unit` |
| §4.1 Hodge $1$-Laplacian | [`DiscreteCalculusAndCurvature.lean`](Papers/arxiv_2609_38988/DiscreteCalculusAndCurvature.lean) | `hodge1Laplacian`, `hodge1LaplacianCLM`, `ker_hodge1LaplacianCLM`, `hodge1LaplacianCLM_eq_simplicialHodgeLaplacian` |
| §4.2–4.3 Incidence & Edge Laplacian | [`EdgeLaplacian.lean`](Papers/arxiv_2609_38988/EdgeLaplacian.lean) | `edgeIncidenceMatrix`, `transpose_mul_self_edgeIncidenceMatrix_eq_lapMatrix`, `edgeLaplacian`, `edgeLaplacianCLM`, `isSelfAdjoint_edgeLaplacianCLM`, `posSemidef_edgeLaplacian`, `ker_edgeLaplacianCLM_eq`, `finrank_ker_edgeLaplacianCLM_add`, `posDef_edgeLaplacian_of_isAcyclic` |
| §4.4 Semigroup & repaired stability | [`EdgeHeatStability.lean`](Papers/arxiv_2609_38988/EdgeHeatStability.lean) | `edgeLaplacianContractionSemigroup`, `posEigenvalueSet`, `minPosEigenvalue`, `minPosEigenvalue_pos`, `norm_le_exp_neg_minPosEigenvalue_of_hasDerivAt`, `norm_semigroup_le_exp_neg_minPosEigenvalue`, `minPosEigenvalue_eq_eigenvalues₀`, `secondSmallestEigenvalue_eq_minPosEigenvalue_iff`, `norm_le_exp_neg_secondSmallestEigenvalue_of_finrank_ker_eq_one`, `exists_curvatureFree_stability_witness` |
| Algorithm 1 | [`EdgeHeatStability.lean`](Papers/arxiv_2609_38988/EdgeHeatStability.lean) | `algoInitInvEdgeWeights`, `eulerStepCLM`, `opNorm_eulerStepCLM_le_one_of_lt_two_div`, `algoUpdateWeights`, `algoNormalizeWeights`, `thresholdGraph` |
| §5 Adjusted Rand Index | [`AdjustedRandIndex.lean`](Papers/arxiv_2609_38988/AdjustedRandIndex.lean) | `contingencyCount`, `clusterSize`, `sumChoosePairs`, `adjustedRandIndex`, `adjustedRandIndex_eq_one_of_rel`, `adjustedRandIndex_finFour_witness` |
| §4.4 Statement discrepancy witnesses | [`EdgeHeatStability.lean`](Papers/arxiv_2609_38988/EdgeHeatStability.lean) & `## Formalization Notes` | `pathThree_unit_spectrum`, `pathThree_counterexample_errata`, `kFour_counterexample_errata` |

## Verification

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2609_38988.DiscreteCalculusAndCurvature \
  Papers.arxiv_2609_38988.MetricOllivierRicci \
  Papers.arxiv_2609_38988.EdgeLaplacian \
  Papers.arxiv_2609_38988.AdjustedRandIndex \
  Papers.arxiv_2609_38988.EdgeHeatStability
lake exe module-system \
  Papers.arxiv_2609_38988.DiscreteCalculusAndCurvature \
  Papers.arxiv_2609_38988.MetricOllivierRicci \
  Papers.arxiv_2609_38988.EdgeLaplacian \
  Papers.arxiv_2609_38988.AdjustedRandIndex \
  Papers.arxiv_2609_38988.EdgeHeatStability
for m in \
  Papers.arxiv_2609_38988.DiscreteCalculusAndCurvature \
  Papers.arxiv_2609_38988.MetricOllivierRicci \
  Papers.arxiv_2609_38988.EdgeLaplacian \
  Papers.arxiv_2609_38988.AdjustedRandIndex \
  Papers.arxiv_2609_38988.EdgeHeatStability; do
  lake exe axioms --module "$m"
done
```
