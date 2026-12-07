# Solving Regularized Multifacility Location Problems with Unknown Number of Centers via Difference-of-Convex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.16576v1` in `namespace Papers.arxiv_2601_16576`.

## Formalization Notes

**Paper**: *Solving Regularized Multifacility Location Problems with Unknown Number of Centers via Difference-of-Convex Optimization*
**Authors**: W. Geremew, V. S. T. Long, N. M. Nam, A. Solano-Herrera
**Version**: `arXiv:2601.16576v1` (January 2026)

The notes below record three statement discrepancies identified in the compiled LaTeX source of `arXiv:2601.16576v1` under the paper's standing assumptions, together with the corresponding Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2601_16576`.

---

### 1. Example 2.5 (Section 2, Step 5): Coordinate Permutations of Global Minimizers

- **Source statement**: For $d = 1$, $F = [-1, 1]$, $A = (0, 1)$ ($n = 2$), $k = 3$, and $\lambda = 1$, Step 1 assumes without loss of generality that $x_1 \le x_2 \le x_3$ by permutation symmetry of $f$, and Step 5 concludes that the global solution set is
  $$S = \left\{ (x_1, x_2, x_3) \in \mathbb{R}^3 \;\middle|\; 0 \le x_1 \le \frac{2}{3},\; x_2 = x_1 + \frac{1}{6},\; x_3 = x_1 + \frac{1}{3} \right\}.$$
- **Issue**: Because $f(x_1, x_2, x_3)$ is invariant under arbitrary permutations of the three center coordinates, every permutation $(x_{\sigma(1)}, x_{\sigma(2)}, x_{\sigma(3)})$ of a point on the ordered segment also attains the global minimum $v_3 = 5/6$ without satisfying $x_2 = x_1 + 1/6$. For instance, $(1/3, 1/6, 0)$ attains objective value $5/6 = v_3$.
- **Counterexample**: `Papers.arxiv_2601_16576.erratum1_ex25_permuted_minimizer` (`Papers/arxiv_2601_16576/ExistenceClustering.lean`).
- **Amended statements**:
  - Ordered slice characterization: `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_and_ordered_iff`.
  - Full $S_3$-orbit characterization of $S(1, A)$: `Papers.arxiv_2601_16576.mem_globalMinimizerSet_ex25_iff`.

---

### 2. Proposition 2.7(ii) (Section 2): Untied Ties Between Distinct Centers

- **Source statement**: Let $\hat{x}_1, \dots, \hat{x}_q$ be the distinct vectors among $x_1, \dots, x_k$, set $\mathcal{C}_s = \{\ell \in \{1, \dots, k\} \mid x_\ell = \hat{x}_s\}$ and $\mathcal{A}_s(X) = \bigcup_{\ell \in \mathcal{C}_s} \mathcal{A}_\ell(X)$, and define $J = \{s \in \{1, \dots, q\} \mid \mathcal{A}_s(X) \neq \emptyset\}$. Proposition 2.7(ii) asserts that $|J| \le \min\{k, n\}$.
- **Issue**: While duplicate centers at the same location are merged by $\mathcal{C}_s$, two *distinct* locations $\hat{x}_s \neq \hat{x}_t$ can still tie for minimum gauge distance to the same demand point $a_i$, making $\mathcal{A}_s(X) \cap \mathcal{A}_t(X) \neq \emptyset$. For $d = 1$, $F = [-1, 1]$, $A = (0, 10)$ ($n = 2$), and distinct centers $X = (-1, 1, 10)$ ($k = q = 3$), we have $\mathcal{A}_1(X) = \{0\}$, $\mathcal{A}_2(X) = \{0\}$, and $\mathcal{A}_3(X) = \{10\}$, so $|J| = 3 > \min\{3, 2\} = 2$.
- **Counterexample**: `Papers.arxiv_2601_16576.erratum2_prop27_counterexample` (`Papers/arxiv_2601_16576/ExistenceClustering.lean`).
- **Amended statements**:
  - Tie-broken natural clusters on distinct centers $\hat{X}$ partition $\{a_1, \dots, a_n\}$ into at most $\min\{k, n\}$ nonempty clusters: `Papers.arxiv_2601_16576.effectiveNaturalIndices_partition_and_card_le_min` and `Papers.arxiv_2601_16576.card_effectiveNaturalIndices_le_min`.
  - Whenever the grouped attractive sets $\{\mathcal{A}_s(X)\}_{s=1}^q$ are pairwise disjoint, $|J| \le \min\{k, n\}$ holds: `Papers.arxiv_2601_16576.card_effectiveClusterIndices_le_min_of_disjoint`.

---

### 3. Subsection 4.2 (Section 4) and Proof of Proposition 6.4 (Section 6): Unsmoothed Gauge in $h_\mu^{(2)}$

- **Source statement**: Equation (26) defines the second DC component of the smoothed objective $f_\mu = g_\mu - h_\mu$ as
  $$h_\mu(X) = \frac{\mu}{2} \sum_{i=1}^n \sum_{\ell=1}^k \left[d\!\left(\frac{x_\ell - a_i}{\mu}; F^\circ\right)\right]^2 + \sum_{i=1}^n \max_{r=1,\dots,k} \sum_{\ell \neq r} \rho_\mu(x_\ell - a_i).$$
  Subsection 4.2 subsequently writes $h_\mu = h_\mu^{(1)} + h^{(2)}$ with the *unsmoothed* gauge $\rho$ in $h^{(2)}(X) = \sum_{i=1}^n \max_{r=1,\dots,k} \sum_{\ell \neq r} \rho(x_\ell - a_i)$ and claims that $Y = Y^1 + Y^2$ with $Y^1 = \nabla h_\mu^{(1)}(X)$ and $Y^2 \in \partial h^{(2)}(X)$ belongs to $\partial h_\mu(X)$. (Similarly, the proof display of Proposition 6.4 repeats $h^{(2)}$ with unsmoothed $\rho$ and writes $\frac{1}{2\mu} \sum d^2(x_\ell - a_i; F^\circ)$ in place of $\frac{\mu}{2} \sum d^2((x_\ell - a_i)/\mu; F^\circ)$.)
- **Issue**: Because $\rho_\mu \neq \rho$ for $\mu > 0$, $h_\mu^{(1)} + h^{(2)} \neq h_\mu$ and subgradients formed using $v_{i\ell} \in \partial \rho(x_\ell - a_i)$ need not belong to $\partial h_\mu(X)$. For $d = 1$, $F = [-1, 1]$, $A = (0, 1/8)$ ($n = 2$), $k = 2$, $\mu = 1$, and $X = (1/4, 1/2)$, Subsection 4.2's active-index construction uniquely produces $Y = (0, 2) \in \partial(h_1^{(1)} + h^{(2)})(X)$, whereas at $Z = (1/4, 3/4)$ one has $h_1(X) + \langle Y, Z - X \rangle = 25/128 + 1/2 = 89/128 > 61/128 = h_1(Z)$, so $Y \notin \partial h_1(X)$.
- **Counterexample**: `Papers.arxiv_2601_16576.erratum3_compY_subgradient_counterexample` (`Papers/arxiv_2601_16576/SmoothingDC.lean`).
- **Amended statements**:
  - Replacing $\rho$ by $\rho_\mu$ and $v_{i\ell} \in \partial \rho(x_\ell - a_i)$ by $\nabla \rho_\mu(x_\ell - a_i) = P((x_\ell - a_i)/\mu; F^\circ)$ yields valid subgradients in $\partial h_\mu(X)$: `Papers.arxiv_2601_16576.mem_hilbertSubdiff_dcaConcavePart` and `Papers.arxiv_2601_16576.dcaConcaveSubgrad_mem_hilbertSubdiff` (`Papers/arxiv_2601_16576/SmoothingDC.lean`), while Subsection 4.2's unsmoothed inclusion for $\partial h^{(2)}(X)$ is also proved separately as `Papers.arxiv_2601_16576.sum_mem_hilbertSubdiff_dcConcavePart`.
  - Proposition 6.4 holds verbatim for $h_\mu$ as defined in Equation (26): `Papers.arxiv_2601_16576.convexOn_univ_dcaConcavePart` (`Papers/arxiv_2601_16576/SmoothingDC.lean`) and `Papers.arxiv_2601_16576.locallyLipschitz_dcaConcavePart` (`Papers/arxiv_2601_16576/ConvergenceDCA.lean`).

## Source & Attribution

- **Title**: *Solving Regularized Multifacility Location Problems with Unknown Number of Centers via Difference-of-Convex Optimization*
- **Author(s)**: W. Geremew, V. S. T. Long, N. M. Nam, A. Solano-Herrera
- **Copyright**: Copyright © 2026 W. Geremew, V. S. T. Long, N. M. Nam, A. Solano-Herrera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16576 (`arXiv:2601.16576v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Sections 1–6 of `arXiv:2601.16576v1`, covering all definitions, lemmas, propositions, theorems, remarks, analytical examples, and algorithmic transition/descent properties (Algorithms 1–4).
- **Non-theorem empirical boundary**: Section 7 (*Numerical Experiments*) evaluates Python implementations of LDCA-K, BDCA, and M-IDCA on Fisher's Iris dataset and synthetic Gaussian/Laplace mixtures and contains no mathematical propositions or theorems.

## Module Map

| Module | Source Coverage | Key Exported Declarations (`Papers.arxiv_2601_16576`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_16576/MinkowskiGauge.lean` | Section 2: Euclidean/Frobenius configuration spaces, nearest-point projection, one-sided polar set, set max norm, Definition 2.1, Lemma 2.2 | `EuclideanMatrix`, `toMatrix`, `frobenius_norm_toMatrix`, `euclideanProj`, `polarSet`, `setMaxNorm`, `lipschitzWith_gauge_polarNorm`, `mem_frontier_iff_gauge_eq_one`, `isGreatest_inner_polarSet_gauge`, `gauge_div_polarNorm_le_norm`, `norm_le_setMaxNorm_mul_gauge`, `gauge_le_mul_norms_gauge_neg` |
| `Papers/arxiv_2601_16576/Defs.lean` | Sections 2 & 4: Regularized objective, optimal value, global/local minimizers, attractive/natural clusters (Definitions 2.6, 2.9, 2.10), Hilbert subdifferential rules, quadratic convex part $g_\mu$ (Eq. (25)) | `dataFidelity`, `fusionPenalty`, `objective`, `optimalValue`, `globalMinimizerSet`, `localMinimizerSet`, `attractiveSet`, `naturalCluster`, `clusterIndexSet`, `nearestCenterIndices`, `dcaConvexPart`, `dcaConvexGrad`, `hasGradientAt_dcaConvexPart` |
| `Papers/arxiv_2601_16576/ExistenceClustering.lean` | Section 2: Theorem 2.3, Example 2.4 ($\lambda = 0$), Example 2.5, Proposition 2.7, Example 2.8 | `tendsto_objective_cobounded_atTop`, `globalMinimizerSet_nonempty_and_isCompact`, `not_tendsto_objective_ex24_cobounded`, `optimalValue_ex25`, `mem_globalMinimizerSet_ex25_iff`, `effectiveNaturalIndices_partition_and_card_le_min`, `card_effectiveClusterIndices_le_min_of_disjoint`, `card_effectiveClusterIndices_ex28` |
| `Papers/arxiv_2601_16576/LocalOptimality.lean` | Section 2: Lemma 2.11, Theorem 2.12, Remark 2.13, Example 2.14, Example 2.15 | `exists_ball_nearestCenterIndices_eq`, `localSubproblemObjective`, `isMinOn_localSubproblemObjective_of_localMin`, `not_mem_localMinimizerSet_ex214Xbar`, `isStrictLocalMin_objective_ex215Xbar`, `globalMinimizerSet_ssubset_localMinimizerSet_ex215` |
| `Papers/arxiv_2601_16576/Stability.lean` | Section 3: Definition 3.1, Lemma 3.2, Theorem 3.3, Definition 3.4, Theorem 3.5 | `lipschitzWith_dataFidelity_data`, `lipschitzWith_optimalValue`, `upperHemicontinuousAt_iff_exists_open`, `upperHemicontinuousAt_globalMinimizerSet`, `upperHemicontinuous_globalMinimizerSet` |
| `Papers/arxiv_2601_16576/SmoothingDC.lean` | Section 4: Unsmoothed DC decomposition (Eq. (22)), Nesterov gauge smoothing (Eq. (23)), smoothed DC model (Eqs. (24), (26)), active-index subgradients (Subsection 4.2), closed-form DCA update (Eq. (31)) | `inf'_eq_sum_sub_sup'_erase`, `objective_eq_dcConvexPart_sub_dcConcavePart`, `smoothedGauge`, `smoothedGauge_eq_norm_sq_sub_infDist_sq`, `hasGradientAt_smoothedGauge`, `smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart`, `tendsto_smoothedObjective_nhdsWithin_zero`, `mem_hilbertSubdiff_dcaConcavePart`, `dcaSubproblemSol`, `isMinOn_dcaSubproblem_iff` |
| `Papers/arxiv_2601_16576/HessianSmoothness.lean` | Section 6: Definition 6.1, Remark 6.2, complete-graph Laplacian trace identity, Theorem 6.3 (full Kronecker-product Hessian) | `strongConvexOn_iff_segment_ineq`, `strongConvexOn_iff_quad_lower_bound`, `strongConvexOn_iff_posSemidef_sub`, `fusionPenalty_eq_trace_lapMatrix_top`, `matrixHessian_dcaConvexPart`, `strongConvexOn_dcaConvexPart`, `lipschitzWith_gradient_dcaConvexPart`, `exists_norm_gradient_dcaConvexPart_sub_eq` |
| `Papers/arxiv_2601_16576/ConvergenceDCA.lean` | Sections 5 & 6: Algorithms 1–4 (DCA, BDCA, M-IDCA, LDCA-K), Proposition 6.4, Theorem 6.5 | `locallyLipschitz_dcaConcavePart`, `dcaIterates`, `isDCASequence_dcaIterates`, `bdca_backtracking_terminates`, `antitone_smoothedObjective_of_isMIDCASequence`, `dataFidelity_prunedCenters_eq`, `objective_prunedCenters_le`, `dca_descent_step`, `isDCACriticalPoint_of_mapClusterPt`, `dca_convergence` |

## Shared Mathematical Carriers

- Minkowski gauge `gauge` (`Mathlib.Analysis.Convex.Gauge`) and set distance `Metric.infDist` (`Mathlib.Topology.MetricSpace.HausdorffDistance`)
- Hilbert-space convex subdifferential `Optimization.hilbertSubdiff` (`PaperLib.Optimization.FirstOrder.BregmanIteration`)
- Berge upper hemicontinuity `UpperHemicontinuousAt` / `UpperHemicontinuous` (`Mathlib.Topology.Semicontinuity.Defs`)
- Strong convexity `StrongConvexOn` (`Mathlib.Analysis.Convex.Strong`) and local Lipschitz continuity `LocallyLipschitz` (`Mathlib.Topology.MetricSpace.Lipschitz`)
- Complete-graph Laplacian `(⊤ : SimpleGraph (Fin k)).lapMatrix ℝ` (`Mathlib.Combinatorics.SimpleGraph.LapMatrix`), Kronecker product `⊗ₖ` (`Mathlib.LinearAlgebra.Matrix.Kronecker`), and Loewner order `Matrix.PosSemidef` (`Mathlib.Analysis.Matrix.Order`)
