# On Parallel and Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author:** Mohammed Alshahrani
- **Source:** `arXiv:2606.05617v1` (`DOI: 10.1016/j.cam.2026.118013`)
- **Umbrella module:** `Papers.arxiv_2606_05617` (`Papers/arxiv_2606_05617.lean`)

## Formalization Notes

Source: Mohammed Alshahrani, *On Parallel and Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization*, `arXiv:2606.05617v1`.

---

### 1. Supporting-Halfspace Normal Sign Between $H(w, A)$ and $w^v = \nabla \|y^v - v\|$

- **Source location (`arXiv:2606.05617v1`, `main.tex`):**
  Section 1 (lines 114–116), Section 2 (line 145, Step 2 and Step 4 on lines 163–165, Proposition 3 on lines 180–182, Theorem 4 on lines 184–189), Section 3 (Algorithm 1 lines 206–213, Proposition 5 lines 220–222), and Section 4 (Algorithm 2 lines 264–273, Theorem 7 lines 283–289).
- **Discrepancy:**
  Line 145 defines the supporting halfspace of $A$ with outer normal $w$ as
  $$
  H(w, A) := \{y \in \mathbb{R}^q : w^T y \le \sup_{a \in A} w^T a\}.
  $$
  Simultaneously, Equation (1) (line 114), Step 2 (line 163), Algorithm 1 (lines 206–207), and Algorithm 2 (lines 264–265) set
  $$
  y^v := \arg\min_{y \in A} \|y - v\|, \qquad z^v := y^v - v, \qquad w^v := \nabla \|z^v\|,
  $$
  and intersect $P_k$ with $H(w^v, A)$. Because $y^v$ minimizes $y \mapsto \|y - v\|$ over the convex set $A$, first-order optimality yields $(w^v)^T (a - y^v) \ge 0$ for all $a \in A$, so $w^v$ is an *inward* normal to $A$ at $y^v$ (whereas Ararat, Ulus, and Umer, *SIAM J. Optim.* 34(3), 2024, set the outer normal equal to $-\nabla\|y^v - v\|$). Furthermore, by Euler's identity for the positively $1$-homogeneous norm, $(w^v)^T (y^v - v) = \|y^v - v\| > 0$ for $v \notin A$, which gives
  $$
  (w^v)^T v < (w^v)^T y^v \le \sup_{a \in A} (w^v)^T a.
  $$
  Hence the farthest vertex $v$ lies strictly inside $H(w^v, A)$ rather than being separated from $A$, and when every vertex of $P_0$ satisfies $(w^v)^T u \le \sup_{a \in A} (w^v)^T a$, the literal update $P_{k+1} = P_k \cap H(w^v, A)$ leaves $P_k = P_0$ unchanged for all $k \ge 0$.
- **Lean counterexample satisfying all standing assumptions (`Papers/arxiv_2606_05617/ErrataWitnesses.lean`):**
  On the $q = 2$ `Ball` benchmark (Example 1, $C = \mathbb{R}^2_+$, $X = \{x \in \mathbb{R}^2 : \|x - (1, 1)\|_2 \le 1\}$, $\Gamma = \mathrm{id}$, `ConvexVectorOpt.standingAssumptions_errataBall`) with compact convex slice $A = (X + \mathbb{R}^2_+) \cap \{y : y_1 + y_2 \le 4\}$ (`ConvexVectorOpt.isUpperImageSlice_errataBall`) and initial polytope $P_0 = \mathrm{conv}\{(0, 0), (4, 0), (0, 4)\} \supseteq A$ (`ConvexVectorOpt.isPolytope_errataBallP0`, `ConvexVectorOpt.errataBallSlice_subset_P0`), the initial Hausdorff error is $\delta_H(P_0, A) = \sqrt{2} - 1 > 0$ (`ConvexVectorOpt.hausdorffDist_errataBallP0_slice_eq`), the unique farthest vertex is $v^0 = (0, 0)$, and $w^{v^0} = (\sqrt{2}/2, \sqrt{2}/2)$ (`ConvexVectorOpt.subproblemNormal_errataBall_zero`). Since $(4, 0) \in A$, $\sup_{a \in A} (w^{v^0})^T a = 2\sqrt{2}$, so $P_0 \subseteq H(w^{v^0}, A)$ (`ConvexVectorOpt.errataBallP0_subset_literalOuterHalfspace`), the literal sequence satisfies $P_k = P_0$ for all $k$ (`ConvexVectorOpt.literalOuterSeq_eq_P0`), fails to form an $H(1, A)$-sequence (`ConvexVectorOpt.not_isHSequence_literalOuterSeq`), fails $\delta_H(P_k, A) \to 0$ (`ConvexVectorOpt.not_tendsto_literalOuterSeq`), and fails $\delta_H(P_k, A) \in O(k^{2/(1-q)})$ (`ConvexVectorOpt.not_isBigO_literalOuterSeq`).
- **Amended formulation:**
  Keep both `ConvexVectorOpt.outerHalfspace` ($H(w, A)$) and `ConvexVectorOpt.inwardHalfspace` ($H(-w, A) = \{y : \inf_{a \in A} w^T a \le w^T y\}$, related by `ConvexVectorOpt.inwardHalfspace_eq_outerHalfspace_neg`), define the subproblem cut `ConvexVectorOpt.subproblemCut` using `inwardHalfspace (subproblemNormal p A v) A`, and prove Proposition 3 (`ConvexVectorOpt.seqNormMinSeq_isHSequence_two`), Theorem 4 (`ConvexVectorOpt.seqNormMinSeq_rate`), Proposition 5 (`ConvexVectorOpt.parallelNormMinSeq_isHSequence_two`, `ConvexVectorOpt.parallelNormMinSeq_rate`), and Theorem 7 (`ConvexVectorOpt.batchNormMinSeq_rate`).

---

### 2. Support-Point Repetition at Non-Smooth Boundary Corners in Step 1 of the Proof of Theorem 7

- **Source location (`arXiv:2606.05617v1`, `main.tex`):**
  Section 4, Step 1 (*Residual counting*) of the proof of Theorem 7 (lines 301–302).
- **Discrepancy:**
  Lines 301–302 write: *"By strict convexity of the norm, each farthest-vertex cut produces a new, distinct support point $y^{(1)}_k \in \partial A$ with cut normal $w^{(1)}_k$ (see the proof of [Lemma 7.7, Ararat et al. 2024])."* Under Standing Assumption 1 (Assumption 1), the upper-image slice $A$ is compact and convex with nonempty interior, but $\partial A$ need not be differentiable (for example, polyhedral or box-constrained CVOPs such as `MOLP`, `Distance`, `MOP7`, and `AP1` have boundary corners with non-singleton normal cones). Strict convexity of $\|\cdot\|_p$ ensures that each subproblem $\min_{y \in A} \|y - v\|$ has a unique minimizer $y^v$ for a fixed $v$, and each step strictly separates $v^{(1)}_k$ so that consecutive deviation vectors $\alpha_k = y^{(1)}_k - \eta u^{(1)}_k$ have distinct unit inward normals $u^{(1)}_k$ whenever $y^{(1)}_i = y^{(1)}_j$, but two distinct outer iterations can project onto the exact same boundary corner $y^{(1)}_i = y^{(1)}_j \in \partial A$. (In Ararat, Ulus, and Umer 2024, Lemma 7.7 counts distinct cut halfspaces/facets rather than distinct support points $y_k \in \partial A$.)
- **Lean counterexample satisfying all standing assumptions (`Papers/arxiv_2606_05617/ErrataWitnesses.lean`):**
  For $C = \mathbb{R}^2_+$, $X = [1, 3] \times [1, 3] \subset \mathbb{R}^2$, and $\Gamma = \mathrm{id}$ (`ConvexVectorOpt.standingAssumptions_errataBox`), with slice $A = (X + \mathbb{R}^2_+) \cap \{y : y_1 + y_2 \le 6\}$ (`ConvexVectorOpt.isUpperImageSlice_errataBox`) and initial polytope $P_0 = \mathrm{conv}\{(0, 1), (1, 1/2), (1, 5), (5, 1)\} \supseteq A$, the Euclidean sequential/batch ($K = 1$) algorithm selects $v^{(1)}_0 = (0, 1)$ at $k = 0$ and $v^{(1)}_1 = (1, 1/2)$ at $k = 1$ (`ConvexVectorOpt.argMaxVertex_errataBox_zero`, `ConvexVectorOpt.argMaxVertex_errataBox_one`), yielding distinct unit cut normals $w^{(1)}_0 = (1, 0) \ne (0, 1) = w^{(1)}_1$ but identical support points $y^{(1)}_0 = (1, 1) = y^{(1)}_1$ (`ConvexVectorOpt.errataBox_support_point_repeats`).
- **Repaired proof (`Papers/arxiv_2606_05617/BatchCutting.lean` and `Papers/arxiv_2606_05617/HSequenceAndPacking.lean`):**
  The $O(k^{2/(1-q)})$ proof in `ConvexVectorOpt.batchNormMinSeq_rate` indexes the deviation vectors $i \mapsto y^{(1)}_i - \eta u^{(1)}_i$ directly over `Fin k` (or the post-burn-in index set $\{K_0, \dots, k - 1\}$), establishes the pairwise separation bound $\mathrm{dist}(\alpha_i, \alpha_j) \ge \varepsilon_k > 0$ for all $i < j$ without assuming $y^{(1)}_i \ne y^{(1)}_j$ (when $y^{(1)}_i = y^{(1)}_j$, separation holds via $\eta \|u^{(1)}_i - u^{(1)}_j\| > 0$), and applies the outer-parallel volume-shell packing bound `ConvexVectorOpt.card_le_of_isSeparatedBy_deviation` directly to the indexed family. Consequently, Theorem 7 holds in full generality under Standing Assumption 1 without any smoothness hypothesis on $\partial A$.

## Source & Attribution

- **Title**: *On Parallel and Batch-Cutting Strategies for Norm-Minimization-Based Convex Vector Optimization*
- **Author(s)**: Mohammed Alshahrani
- **Copyright**: Copyright © 2026 Mohammed Alshahrani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05617 (`arXiv:2606.05617`); DOI: https://doi.org/10.1016/j.cam.2026.118013
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2606_05617` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

Every formal mathematical definition, standing hypothesis, proposition, theorem, remark-level convergence claim, speedup bound, and benchmark test problem in Sections 1–5 of `arXiv:2606.05617v1` is formalized on Euclidean spaces (`EuclideanSpace ℝ (Fin q)`), $\ell_p$ norms (`PiLp`), closed convex cones (`ProperCone`), convex polytopes (`Convex.IsPolytope`), and Pompeiu–Hausdorff distances (`Metric.hausdorffDist`):

- **CVOP preliminaries and slices (Section 2, Assumption 1):** solid, pointed, nontrivial, polyhedral ordering cones (`ConvexVectorOpt.IsCvopCone`), cone partial order (`ConvexVectorOpt.coneLe`), $C$-convexity (`ConvexVectorOpt.IsConeConvexOn`), standing assumptions (`ConvexVectorOpt.StandingAssumptions`), upper images (`ConvexVectorOpt.upperImage`), and existence of compact convex upper-image slices with nonempty interior (`ConvexVectorOpt.exists_isUpperImageSlice_of_standingAssumptions`).
- **$\ell_p$ subproblem geometry and $H(r, A)$-sequences (Section 2, Equation (1), Definition 2, Proposition 3, Theorem 4):** strict convexity and Fréchet gradients of $\ell_p$ norms for $p \in (1, \infty)$, $\ell_p$–$\ell_2$ norm equivalence, unique closest-point projections (`ConvexVectorOpt.lpProj`), polytope vertex attainment of Hausdorff distance, $H(1, A)$ and $H(r, A)$ outer-approximation sequences (`ConvexVectorOpt.IsHSequence`), and the $O(k^{2/(1-q)})$ Hausdorff convergence rate (`ConvexVectorOpt.seqNormMinSeq_rate`, `ConvexVectorOpt.seqNormMinSeq_isBigO`).
- **Synchronous parallel algorithm and Amdahl's law (Section 3, Algorithm 1, Proposition 5, Equations (4)–(5)):** explicit modulo partitioning of polytope vertices across $W \ge 1$ workers (`ConvexVectorOpt.workerPartition`), per-worker subproblem evaluation and global reduction (`ConvexVectorOpt.parallelNormMinSeq`), exact trajectory agreement with the sequential algorithm (`ConvexVectorOpt.parallelNormMinSeq_eq_seqNormMinSeq`), and Amdahl's per-iteration speedup inequality (`ConvexVectorOpt.amdahl_speedup_le`, `ConvexVectorOpt.amdahl_speedup_le_workers`).
- **Batch-cutting algorithm, $O(k^{2/(1-q)})$ rate, and adaptive metrics (Section 4, Algorithm 2, Theorem 7, Remarks 8–9, Proposition 10):** eligible-vertex filtering and score-sorted $K$-cut batch selection (`ConvexVectorOpt.batchCutSet`, `ConvexVectorOpt.batchNormMinSeq`), single-cut tightening (`ConvexVectorOpt.batchNormMinSeq_hausdorffDist_le_single_cut`), the outer-parallel volume-shell packing bound (`ConvexVectorOpt.card_le_of_isSeparatedBy_deviation`), the $O(k^{2/(1-q)})$ convergence rate and finite $\varepsilon$-termination (`ConvexVectorOpt.batchNormMinSeq_rate`, `ConvexVectorOpt.batchNormMinAlg_le_and_termination`), adaptive positive-definite inner-product metrics achieving the $O(k^{1/(1-q)})$ $H(r, A)$ rate with $r = (\sup_k \sqrt{\lambda_{\max}(M_k)/\lambda_{\min}(M_k)})^{-3}$ (`ConvexVectorOpt.adaptiveNormMinSeq_isHSequence`, `ConvexVectorOpt.adaptiveNormMinSeq_rate`), and the combined parallel/batch speedup factorization (`ConvexVectorOpt.combined_speedup_eq`, `ConvexVectorOpt.combined_speedup_le_of_cost_ge`).
- **Benchmark test problems (Sections 5.2–5.3, Examples 1–7):** all eight CVOP test problems (`Ball`, `Distance`, `Jahn`, `Ellipsoid` in 3D and 4D, `MOLP`, `MOP7`, and `AP1`) proved to satisfy `ConvexVectorOpt.StandingAssumptions`, end-to-end instantiations of the sequential, parallel, and batch convergence theorems on `Ball`, and positive definiteness and spectral bounds for the empirical regularized metric $M_k = \varepsilon_0 I + \frac{1}{k}\sum_{i=1}^k u_i u_i^T$ (`ConvexVectorOpt.empiricalAdaptiveMatrix`).

Empirical MATLAB/CVX runtime tables, log-log regression slopes, numerical conditioning discussion, heuristic LP-probe timings, and open research directions in Sections 5.3–6 are experimental or open-problem commentary rather than formal mathematical statements. Two statement/proof-step discrepancies in `arXiv:2606.05617v1` are documented with standing-assumption-compliant counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Label | Module | Key Declarations |
|:--- |:--- |:--- |
| §2 Preliminaries (Problem (P), Assumption 1) | `Papers/arxiv_2606_05617/CvopSetting.lean` | `ConvexVectorOpt.IsCvopCone`, `ConvexVectorOpt.IsConeConvexOn`, `ConvexVectorOpt.StandingAssumptions`, `ConvexVectorOpt.upperImage`, `ConvexVectorOpt.IsUpperImageSlice`, `ConvexVectorOpt.exists_isUpperImageSlice_of_standingAssumptions`, `ConvexVectorOpt.outerHalfspace`, `ConvexVectorOpt.inwardHalfspace` |
| §2 & §4 $\ell_p$ subproblem geometry (Equation (1)) | `Papers/arxiv_2606_05617/LpNormGeometry.lean` | `ConvexVectorOpt.lpNorm`, `ConvexVectorOpt.lpNormGrad`, `ConvexVectorOpt.hasGradientAt_lpNorm`, `ConvexVectorOpt.lpProj`, `ConvexVectorOpt.existsUnique_isMinOn_lpDist`, `ConvexVectorOpt.inner_lpNormGrad_sub_lpProj_nonneg`, `ConvexVectorOpt.exists_mem_extremePoints_infDist_eq_hausdorffDist`, `ConvexVectorOpt.lpHausdorffDist` |
| §2 & §4 $H(r, A)$-sequences & shell packing (Definition 2, Equation (2)) | `Papers/arxiv_2606_05617/HSequenceAndPacking.lean` | `ConvexVectorOpt.IsHSequence`, `ConvexVectorOpt.infDist_deviation_eq`, `ConvexVectorOpt.norm_deviation_sub_ge_of_inner_supp`, `ConvexVectorOpt.card_le_of_isSeparatedBy_deviation`, `ConvexVectorOpt.isHSequence_rate_one_div_sub_one`, `ConvexVectorOpt.isHSequence_isBigO` |
| §2 & §3 Sequential & parallel algorithms, Amdahl's law (Algorithm 1, Proposition 5, Equation (5)) | `Papers/arxiv_2606_05617/NormMinimization.lean` | `ConvexVectorOpt.subproblemSol`, `ConvexVectorOpt.subproblemCut`, `ConvexVectorOpt.seqNormMinSeq`, `ConvexVectorOpt.parallelNormMinSeq`, `ConvexVectorOpt.parallelNormMinSeq_eq_seqNormMinSeq`, `ConvexVectorOpt.amdahl_speedup_le`, `ConvexVectorOpt.amdahl_speedup_le_workers` |
| §2 & §4 Batch-cutting algorithm & $O(k^{2/(1-q)})$ rate (Proposition 3, Theorem 4, Algorithm 2, Theorem 7, Remark 9) | `Papers/arxiv_2606_05617/BatchCutting.lean` | `ConvexVectorOpt.seqNormMinSeq_isHSequence_two`, `ConvexVectorOpt.parallelNormMinSeq_isHSequence_two`, `ConvexVectorOpt.batchCutSet`, `ConvexVectorOpt.batchNormMinSeq`, `ConvexVectorOpt.batchNormMinSeq_rate`, `ConvexVectorOpt.batchNormMinAlg_le_and_termination`, `ConvexVectorOpt.seqNormMinSeq_rate`, `ConvexVectorOpt.parallelNormMinSeq_rate` |
| §4 & §5.3 Adaptive metrics & combined speedup (Remark 8, Proposition 10, §5.3) | `Papers/arxiv_2606_05617/AdaptiveMetrics.lean` | `ConvexVectorOpt.adaptiveNorm`, `ConvexVectorOpt.condNumber`, `ConvexVectorOpt.adaptiveNormMinSeq`, `ConvexVectorOpt.adaptiveNormMinSeq_isHSequence`, `ConvexVectorOpt.adaptiveNormMinSeq_rate`, `ConvexVectorOpt.empiricalAdaptiveMatrix`, `ConvexVectorOpt.combined_speedup_eq`, `ConvexVectorOpt.combined_speedup_le_of_cost_ge` |
| §5.2 Benchmark problems (Examples 1–7) | `Papers/arxiv_2606_05617/TestProblems.lean` | `ConvexVectorOpt.ball_standingAssumptions`, `ConvexVectorOpt.distance_standingAssumptions`, `ConvexVectorOpt.jahn_standingAssumptions`, `ConvexVectorOpt.ellipsoid_standingAssumptions`, `ConvexVectorOpt.molp_standingAssumptions`, `ConvexVectorOpt.mop7_standingAssumptions`, `ConvexVectorOpt.ap1_standingAssumptions`, `ConvexVectorOpt.ballTwo_batchNormMinSeq_rate_three_halves` |
| Statement & proof-step counterexamples | `Papers/arxiv_2606_05617/ErrataWitnesses.lean` | `ConvexVectorOpt.literalOuterSeq_eq_P0`, `ConvexVectorOpt.not_isHSequence_literalOuterSeq`, `ConvexVectorOpt.not_tendsto_literalOuterSeq`, `ConvexVectorOpt.not_isBigO_literalOuterSeq`, `ConvexVectorOpt.errataBox_support_point_repeats` |
