# PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP (`arXiv:2602.23967v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms of the mathematical framework, restricted Wolfe
duality, primal–dual hybrid gradient (PDHG) operators, reflected Halpern acceleration, PID
primal–dual weight control, adaptive inner stopping tolerances, KKT and normalized $L_\infty$
termination criteria, primal/dual infeasibility certificates, and Lasso epigraph QP reformulation
from Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, and Yinyu Ye, *PDHCG-II: An Enhanced
Version of PDHCG for Large-Scale Convex QP* (`arXiv:2602.23967v1`).

## Source & Attribution

- **Title**: *PDHCG-II: An Enhanced Version of PDHCG for Large-Scale Convex QP*
- **Author(s)**: Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, Yinyu Ye
- **Copyright**: Copyright © 2026 Hongpei Li, Yicheng Huang, Huikang Liu, Dongdong Ge, Yinyu Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.23967 (`arXiv:2602.23967v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All mathematical definitions, theorems, and proofs in this formalization are verified under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the isolated
  namespace `Papers.arxiv_2602_23967`.
- **Formalized mathematical content**:
  - Two-sided box- and affine-constrained convex quadratic program (Section 2, Eq. (1),
    `text/algo.tex:5-11`), sign-restriction cones $\mathcal{Y}$ and $\mathcal{R}$ with Euclidean
    metric projections, extended-real and real box support functionals $p(z; l, u)$, restricted
    Wolfe dual (Eq. (2), `text/algo.tex:14-19`), weak duality, minimax saddle-point equivalence
    (Eq. (3), `text/algo.tex:44-48`), and sparse-plus-low-rank structured Hessian decomposition
    $Q = P + R^\top R$ (Eq. (5), `text/algo.tex:110-112`).
  - PDHG primal proximal subproblem (Section 2.1, Eq. (4a), `text/algo.tex:55`) with closed-form
    diagonal Hessian projection, over-relaxation extrapolation (Eq. (4b), `text/algo.tex:56`),
    Moreau proximal dual ascent (Eq. (4c), `text/algo.tex:57`), Chambolle–Pock metric positivity,
    and metric firm nonexpansiveness of the single-step PDHG operator (Sections 2.1–2.2).
  - Reflected Halpern iteration scheme with Lieder's $O(1/(k+1))$ fixed-point residual rate in the
    Chambolle–Pock metric (Section 3.1, Eq. (6), `text/enhance.tex:10-21`), primal–dual step-size
    reparameterization $\tau_k = \eta_k / \omega_k, \sigma_k = \eta_k \omega_k$ with PID weight
    update (Section 3.2, Eqs. (7)–(9), `text/enhance.tex:30-46`), and monotonic adaptive inner
    stopping tolerances (Section 3.3, Eq. (10), `text/enhance.tex:55-57`).
  - KKT optimality conditions (Section 4.1, Eqs. (11a)–(11c), `text/kkt.tex:7-13`), saddle-point
    ↔ KKT equivalence, polyhedral KKT necessity without Slater interiority, Frank–Wolfe attainment
    and strong duality, the natural proximal-gradient stationarity residual (`text/kkt.tex:15-16`),
    and normalized $L_\infty$ primal, dual, and duality-gap termination criteria (Section 4.2,
    Eqs. (12)–(15), `text/kkt.tex:20-40`) with quantitative $L_\infty$ and $L_2$ violation bounds.
  - Farkas dual ray theorem of alternatives for primal infeasibility (`text/infeasibility.tex:7-18`),
    the `PRIMAL_INFEASIBLE` termination criterion (Section 5.1, Eq. (16),
    `text/infeasibility.tex:25-28`), recession cones of extended boxes, primal unboundedness
    characterization via dual infeasibility rays (Section 5.2, Eqs. (17a)–(17d) and Theorem 5.1,
    `text/infeasibility.tex:35-88`), and the `DUAL_INFEASIBLE` termination criterion (Eq. (18),
    `text/infeasibility.tex:91-93`).
  - Shifted geometric mean $\text{SGM}_{10}$ with AM–GM upper bound (Section 6.2, Eq. (20),
    `text/exp.tex:25-27`), $\ell_1$-regularized Lasso problem (Section 6.4, Eq. (21),
    `text/exp.tex:111-113`), its equivalent epigraph quadratic program reformulation (Eq. (22),
    `text/exp.tex:115-121`), and canonical embedding into the two-sided convex QP model.
- **Empirical content outside formal scope**: Hardware benchmark timings and solver comparisons
  on the Maros–Mészáros, Mittelmann, LIBSVM, and SuiteSparse datasets in Section 6 are empirical
  computational experiments and are not formalized as mathematical theorems.

## Formalization Notes

- **Reflected Halpern update (Section 3.1, Eq. (6), `text/enhance.tex:10-21`)**: The displayed
  update formula reads
  $$z^{k+1} = (1+\theta)\left(\frac{k+1}{k+2}\,\mathrm{PDHG}(z^k) + \frac{1}{k+2}\,z^0\right) - \theta z^{k-1}.$$
  `pdhcgHalpernSeq` formalizes this literal display, while `not_tendsto_pdhcgHalpernSeq_zero_one_one`
  proves that for $\theta \ne 0$ (specifically $T \equiv 0$, $\theta = 1$, $z_0 = 1$) the
  $-\theta z^{k-1}$ term prevents convergence to the unique fixed point ($|z^{2m}| \ge 1/3$ for
  all $m$, violating Lieder's $O(1/(k+1))$ bound at $k = 4$). Accordingly, Lieder's $O(1/(k+1))$
  fixed-point residual rate is proved for `pdhcgHalpernSeq` at $\theta = 0$
  (`metricNorm_sub_pdhcgHalpernSeq_zero_pdhgStep_le`) and for the standard convergent reflected
  Halpern scheme `reflectedHalpernSeq` / `MonotoneOperator.reflectedHalpernIter`
  (`metricNorm_sub_reflectedHalpernIter_pdhgStep_le`), which places the reflection inside the
  $\frac{k+1}{k+2}$ weight.
- **Primal infeasibility termination criterion (Section 5.1, Eq. (16),
  `text/infeasibility.tex:25-28`)**: Together with the displayed residual inequality in Eq. (16)
  (`text/infeasibility.tex:27`), the preceding prose (`text/infeasibility.tex:25`) requires that
  the candidate dual ray $\tilde{y} = \mathrm{proj}_{\mathcal{Y}}(\Delta y)$ yields a strictly
  positive improving direction for the dual ray objective,
  $-p(-A^\top \tilde{y}; l_v, u_v) - p(\tilde{y}; l_c, u_c) > 0$.
  `SatisfiesPrimalInfeasTermination` includes both conditions so that $\Delta y = 0$ is excluded
  (`not_satisfiesPrimalInfeasTermination_zero`) and zero-tolerance termination matches
  `IsPrimalInfeasibilityRay` unconditionally
  (`satisfiesPrimalInfeasTermination_zero_iff_isPrimalInfeasibilityRay`).
- **Recession cone notation (Section 5.2, `text/infeasibility.tex:45`)**: The displayed definition
  of $\mathrm{Recc}(\mathcal{Z})$ prints $s \in \mathcal{S}$ as a typographical slip for
  $z_0 \in \mathcal{Z}$; the formalization reuses TauCeti's `Set.recessionCone ℝ`
  (`mem_recessionCone_extendedBox_iff`).
- **Primal feasibility in Theorem 5.1 (Section 5.2, Theorem 5.1, `text/infeasibility.tex:48-54`)**:
  The statement of Theorem 5.1 (`text/infeasibility.tex:48-50`) omits primal feasibility, although
  its proof invokes an arbitrary feasible point $x_0$ (`text/infeasibility.tex:53`) and primal
  feasibility is mathematically necessary for the $(\Leftarrow)$ implication (witnessed by the
  primal-infeasible `Fin 2` counterexample `exists_fin2_infeasible_dualRay_not_unbounded`).
  `isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay` makes
  `(twoSidedQPFeasibleSet A lv uv lc uc).Nonempty` explicit, while
  `exists_isDualInfeasibilityRay_of_isTwoSidedQPUnbounded` proves $(\Rightarrow)$ without that
  hypothesis.
- **Lasso epigraph phrasing (Section 6.4, Eqs. (21)–(22), `text/exp.tex:110-121`)**: The prose at
  `text/exp.tex:114` refers to Eq. (22) as arising "when considering its dual form", whereas Eq. (22)
  is the epigraph QP reformulation of Eq. (21) (`isLassoOpt_iff_exists_lassoEpigraphOpt`,
  `sInf_lassoObj_eq_sInf_lassoEpigraphObj`).

## Module Overview

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Eq. (1)) | `Papers/arxiv_2602_23967/PrimalQP.lean` | `IsTwoSidedQPFeasible`, `twoSidedQPObj`, `convexOn_twoSidedQPObj`, `isTwoSidedQPPrimalOpt_iff_inner_nonneg`, `dualBoundCone`, `reducedCostCone`, `dualBoundConeProj`, `reducedCostConeProj` |
| Section 2 (Eqs. (2)–(3), (5)) | `Papers/arxiv_2602_23967/WolfeDual.lean` | `boxPenalty`, `iSup_inner_eq_boxPenaltyEReal`, `IsWolfeDualFeasible`, `wolfeDualObj`, `wolfeDualObj_le_twoSidedQPObj`, `IsQPSaddlePoint`, `iInf_iSup_qpSaddleLagrangian_eq`, `structuredHessian`, `exists_fin2_mixed_structured_qp` |
| Sections 2.1–2.2 (Eqs. (4a)–(4c)) | `Papers/arxiv_2602_23967/PDHGScheme.lean` | `pdhgPrimalStep`, `existsUnique_pdhgPrimalStep`, `pdhgPrimalStep_diagonal`, `pdhgDualStep`, `isMaxOn_pdhgDualProxObj_pdhgDualStep`, `pdhgStep`, `isFixedPt_pdhgStep_iff_isQPSaddlePoint`, `chambollePockCLM`, `isMetricFirmlyNonexpansive_pdhgStep` |
| Section 3 (Eqs. (6)–(10)) | `Papers/arxiv_2602_23967/AccelerationControl.lean` | `pdhcgHalpernSeq`, `not_tendsto_pdhcgHalpernSeq_zero_one_one`, `reflectedHalpernSeq`, `metricNorm_sub_reflectedHalpernIter_pdhgStep_le`, `pdhgStepsize_default_mul_norm_sq_lt_one`, `primalDualImbalance`, `pidWeightSeq`, `log_pidWeightSeq_succ`, `adaptiveInnerTolSeq`, `adaptiveInnerTolSeq_antitone`, `exists_fin2_pdhg_diagonal_witness` |
| Section 4.1 (Eqs. (11a)–(11c)) | `Papers/arxiv_2602_23967/KKTConditions.lean` | `IsTwoSidedQPKKT`, `isQPSaddlePoint_iff_isTwoSidedQPKKT`, `exists_isTwoSidedQPKKT_of_isTwoSidedQPPrimalOpt`, `sInf_twoSidedQPObj_eq_sSup_wolfeDualObj`, `qpNaturalResidual`, `isTwoSidedQPKKT_iff_qpNaturalResidual_eq_zero` |
| Section 4.2 (Eqs. (12)–(15)) | `Papers/arxiv_2602_23967/TerminationCriteria.lean` | `eucLinfNorm`, `norm_le_sqrt_card_mul_eucLinfNorm`, `qpPrimalResidual`, `qpDualResidual`, `qpGapResidual`, `SatisfiesQPTermination`, `satisfiesQPTermination_zero_iff_isTwoSidedQPKKT`, `exists_fin2_kkt_and_termination_witness` |
| Section 5 (Eqs. (16)–(18), Theorem 5.1) | `Papers/arxiv_2602_23967/Infeasibility.lean` | `IsPrimalInfeasibilityRay`, `exists_isPrimalInfeasibilityRay_iff_isEmpty_twoSidedQPFeasibleSet`, `SatisfiesPrimalInfeasTermination`, `mem_recessionCone_extendedBox_iff`, `IsDualInfeasibilityRay`, `isTwoSidedQPUnbounded_iff_exists_isDualInfeasibilityRay`, `exists_fin2_infeasible_dualRay_not_unbounded`, `SatisfiesDualInfeasTermination`, `exists_fin2_infeasibility_witnesses` |
| Section 6 (Eqs. (20)–(22)) | `Papers/arxiv_2602_23967/LassoReformulation.lean` | `shiftedGeomMean10`, `shiftedGeomMean10_le_mean`, `lassoObj`, `lassoEpigraphObj`, `isLassoOpt_iff_exists_lassoEpigraphOpt`, `sInf_lassoObj_eq_sInf_lassoEpigraphObj`, `isLassoEpigraphFeasible_iff_isTwoSidedQPFeasible`, `exists_fin2_lasso_reformulation_witness` |
