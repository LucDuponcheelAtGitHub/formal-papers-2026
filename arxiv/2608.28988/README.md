# $\mathrm{B}^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear Optimization with SOS2 Constraints

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, branch-and-bound pruning and branching rules, batched Primal-Dual Hybrid Gradient (PDHG) and reflected Halpern operator theory, block-tiled ragged sparse matrix-vector multiplication ($\mathrm{B}^2$-SpMV), SOS2 feasibility repair and batched feasibility pump, evaluation metrics, batch-saturation sizing formulas, and benchmark problem families from Guan, Luo, Li, Chen, and Xu (`arXiv:2608.28988`, submitted 2026-08-29). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Row-Wise Worst-Case Slack Post-Processing in Block-Angular Resource Allocation

- **Source location**: `sections/appendix.tex`, Appendix G.3 (line 440):
  > "After the boxes are imposed, the right-hand sides of both blocks are post-processed by adding a uniform slack $s \sim \mathcal{U}(5, 30)$ on top of the worst-case left-hand side $\min_{x \in [\underline{x}, \overline{x}]} A_{i,:}\,x$ for each row $i$, so that the linear feasibility region $\{x : Ax \le c, \underline{x} \le x \le \overline{x}\}$ is non-empty by construction."
- **Mathematical observation**: Because the entries of $A^{\mathrm{loc}}_g$ and $A^{\mathrm{glob}}$ are drawn from $\mathcal{U}(-2, 2)$ and can take both positive and negative signs, each row's minimum $\min_{x \in [\underline{x}, \overline{x}]} A_{i,:}\,x$ is attained at a row-dependent box corner $x^{(i)} \in [\underline{x}, \overline{x}]$ ($x^{(i)}_j = \underline{x}_j$ when $A_{i,j} \ge 0$, and $x^{(i)}_j = \overline{x}_j$ when $A_{i,j} < 0$). Adding $s_i \ge 0$ guarantees that each individual halfspace $\{x \in [\underline{x}, \overline{x}] : A_{i,:}\,x \le c_i\}$ is nonempty, but when two rows assign opposite signs to the same variable over a wide box $[\underline{x}, \overline{x}]$, their respective minimizers can be incompatible and the joint intersection $\{x \in [\underline{x}, \overline{x}] : Ax \le c\}$ can be empty.
- **Formalization in [`Benchmarks.lean`](Papers/arxiv_2608_28988/Benchmarks.lean)**:
  - `singleRow_feasible_of_worstCaseSlack` proves the valid single-row conclusion: every individual row constraint $A_{i,:}\,x \le \min_{y \in [\underline{x}, \overline{x}]} A_{i,:}\,y + s_i$ ($s_i \ge 0$) is satisfied by its row-wise box minimizer `boxRowMinimizer`.
  - `resourceAlloc_worstCaseSlack_empty_counterexample` constructs an explicit valid instance `counterexampleResourceAllocInstance` satisfying all standing assumptions of Appendix G.3 ($A_{i,j} \in [-2, 2]$, slacks $s_i = 5 \in [5, 30]$, tight active box $[\underline{x}_0, \overline{x}_0] = [0.01 + 0.15 \cdot 19.99,\; 20 - 0.15 \cdot 19.99] = [3.0085, 17.0015]$ within the nominal PWL range $[0.01, 20]$) where each individual row is feasible, yet the two rows $2 x_0 \le 11.017$ and $-2 x_0 \le -29.003$ require $x_0 \le 5.5085$ and $x_0 \ge 14.5015$, yielding an empty joint feasible set.
  - Three sharp sufficient conditions guaranteeing joint SOS2-PWL feasibility are proved:
    1. `resourceAlloc_feasible_of_reference_slack`: choosing slacks relative to a common reference point $x_0 \in [\underline{x}, \overline{x}]$ (so $c_i \ge A_{i,:}\,x_0$) guarantees global SOS2-PWL feasibility.
    2. `midpoint_feasible_under_worstCaseSlack_iff`: under row-wise worst-case slack, the box midpoint $(\underline{x} + \overline{x})/2$ is jointly feasible if and only if $\frac{1}{2}\sum_j |A_{i,j}|(u_j - \ell_j) \le s_i$ for every row $i$.
    3. `resourceAlloc_feasible_of_uniform_col_sign`: if every column $j$ has uniform sign across all local and global rows, then all rows share a common box-corner minimizer and row-wise worst-case slack guarantees global SOS2-PWL feasibility.

## Source & Attribution

- **Title**: *B$^3$-PWL: GPU-Batched Branch-and-Bound for Piecewise-Linear Optimization with SOS2 Constraints*
- **Author(s)**: Yilin Guan, Shuqing Luo, Pingzhi Li, Tianlong Chen, Kaidi Xu
- **Copyright**: Copyright © 2026 Yilin Guan, Shuqing Luo, Pingzhi Li, Tianlong Chen, Kaidi Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28988 (`arXiv:2608.28988v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

- [`Papers/arxiv_2608_28988/Formulation.lean`](Papers/arxiv_2608_28988/Formulation.lean): Formalizes Section 3:
  - SOS2-constrained piecewise-linear optimization problems (`PwlProblem`, `PwlSolution`, `PwlProblem.IsSos2Feasible`) and equivalence with planar breakpoint-graph membership (`isSos2Feasible_iff_isOnPwlGraph`).
  - Branch-and-bound search nodes (`BabNode`), interval restrictions, node LP relaxations, optimal value bounds (`BabNode.lpRelax_sInf_le_subproblem_sInf`, `BabNode.rootLpRelax_sInf_le_nodeLpRelax_sInf`), fathoming by infeasibility, objective bound, and SOS2 integrality, Beale–Tomlin overlapping branching partitions (`BabNode.isSubproblemFeasible_branch_iff`), automatic SOS2 satisfaction on width-one leaves (`BabNode.isSubproblemFeasible_of_leaf_lp`), and a nonconvex tent-function gap-closure witness (`witnessTentProblem`).
- [`Papers/arxiv_2608_28988/BatchedPdhg.lean`](Papers/arxiv_2608_28988/BatchedPdhg.lean): Formalizes Sections 4.2–4.3 and Appendix C:
  - Presolved, Ruiz-scaled boxed LP tasks (`BoxedLpTask`), box projection variational inequalities and firm nonexpansiveness, inner PDHG updates (`pdhgPrimal`, `pdhgExtrapolate`, `pdhgDual`), soft-thresholding dual equivalence (`pdhgDual_eq_softThreshold`), KKT fixed-point optimality characterization (`isFixedPt_pdhgStep_iff_kkt`, `isOptimal_of_isFixedPt_pdhgStep`), Chambolle–Pock bilinear form energy identities, firm nonexpansiveness, and spectral conditioning (`pdhgChambollePockBilinear_posDef`).
  - Reflected Halpern iteration (`reflectedHalpernPdhg`) and its $O(1/((1+\gamma)(k+1)))$ fixed-point residual decay (`reflectedHalpernPdhg_residual_le`), heterogeneous batched PDHG across ragged dimensions (`RaggedBatch`, `batchedPdhgStep`), and block-tiled ragged sparse matrix-vector multiplication (`BlockedSparseMatrix`, `b2Spmv`, `b2SpmvTranspose`, `b2Spmv_eq_mulVec`, `b2SpmvTranspose_eq_mulVec_transpose`, `numPacked_le_total_tiles`).
- [`Papers/arxiv_2608_28988/FeasibilitySearch.lean`](Papers/arxiv_2608_28988/FeasibilitySearch.lean): Formalizes Section 4.4, Section 5.1, and Appendix F:
  - Two-stage unified feasibility search: SOS2 repair primal heuristic (`repairSolution`, `repairSolutionFull`) with simplex feasibility, interval support, SOS2 satisfaction, linear/box feasibility lifting, and exact idempotence (`repairSolutionFull_eq_of_isNodeSubproblemFeasible`), together with the batched objective feasibility pump (`fpAlpha`, `fpGamma`, `fpObjective`) and simplex optimality of SOS2 proximity targets (`fpProximity_simplex_optimality`).
  - Evaluation metrics (`isEffOpt`, `shiftedGeoMean`, `geoSpeedup`) and batch-saturation sizing formulas (`splitDepth`, `splitDepth_batch_saturation`, `nextBatchSize`, `nextBatchSize_mul_le`).
- [`Papers/arxiv_2608_28988/Benchmarks.lean`](Papers/arxiv_2608_28988/Benchmarks.lean): Formalizes Appendix G:
  - Portfolio optimization (`PortfolioInstance`), multi-period workforce scheduling (`WorkforceInstance`), and block-angular resource allocation (`ResourceAllocInstance`) formulations, canonical embeddings into `PwlProblem`, exact feasibility and objective equivalences, variable/constraint count identities, tight-box multi-segment forcing (`portfolio_tightBox_no_single_segment`), and worst-case slack post-processing analysis (see `## Formalization Notes`).

## Reusable Library Extensions

- `PaperLib.Optimization.IntegerProgramming.Sos2.Basic`: Universe-independent SOS2 support characterizations, adjacent-pair support localization, two-point support cardinality bound, planar piecewise-linear breakpoint graphs, exact SOS2 convex-combination graph equivalence, and single-valued vertical functionality under strictly monotone breakpoints.
- `PaperLib.Optimization.IntegerProgramming.Sos2.Repair`: Discrete index-interval support restrictions, automatic SOS2 on width-one intervals, Beale–Tomlin overlapping branching partitions, straddling-segment counterexamples to disjoint splits, interval clipping, canonical active-segment selection, adjacent-segment barycentric weight repair, interior breakpoint invariance, and exact idempotence.

## Scope & Verification Notes

- All mathematical definitions, optimization models, algorithmic operators, convergence/residual bounds, repair and feasibility-pump properties, metric definitions, sizing bounds, and benchmark reductions in `arXiv:2608.28988` are formalized and verified in Lean 4 under standard Lean axioms.
- Empirical GPU wall-clock benchmarks, solver runtime tables, and hardware timing measurements reported in Section 5 and Appendices D–E are experimental observations rather than mathematical theorems.
