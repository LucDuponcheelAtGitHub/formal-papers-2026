# Adaptive Dimension Reduction for Overlapping Group Sparsity (`arXiv:2601.20697v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Yifan Bai, Clarice Poon, and Jingwei Liang, *Adaptive Dimension Reduction for Overlapping Group Sparsity*, [arXiv:2601.20697](https://arxiv.org/abs/2601.20697) (`arXiv:2601.20697v1`).

## Modules

- [`Papers/arxiv_2601_20697.lean`](Papers/arxiv_2601_20697/) — Umbrella module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2601_20697/Defs.lean) — Lifted index space `LiftedIdx`, lifting operator `liftOp`, overlapping group norm `overlappingGroupNorm`, lifted $\ell_{1,2}$-norm `liftedGroupL12Norm`, objective `groupLassoObj`, extended supports/subspaces (`activeGroups`, `extCoordSupp`, `extGroupSupp`, `extLiftedCoordSupp`, `coordSubspace`, `coordProj`), effective lifting operator `effLiftOp`, and dual certificates `lassoCert` and `ognCert`.
- [`LiftingProperties.lean`](Papers/arxiv_2601_20697/LiftingProperties.lean) — Structural properties of $L$ (`fact:L`), projection identities (`lemma:proj`, `lem:lemma2.4`), extended-support inclusions (`main.tex:252,259`), invertibility of $\widehat{L}^\top \widehat{L}$ (`lem:hatL_full_rank`, `rem:widehat_eq`), subdifferential chain rule (`eq:subdiff_l2`), and KKT / proximal optimality (`eq:opt-cnd`, `eq:KKT_lasso`).
- [`Certificates.lean`](Papers/arxiv_2601_20697/Certificates.lean) — LASSO certificate screening (`prop:lasso_certificate`, `eq:beta_Gt`, `eq:lasso_certificate`, `remark:degeneracy`), OGN certificate optimality and link inequality (`prop:ogn_certificate`, `prop:link_two`, nonoverlapping coincidence), `example:inequality`, Appendix C discarded-term formulas (`eq:two_terms`, `fig:two_terms`), and Section 4.2 FoGLASSO and Lee–Xing static screening comparisons.
- [`AdaDROPS.lean`](Papers/arxiv_2601_20697/AdaDROPS.lean) — Restricted subproblems (`eq:restricted_problem_k`), AdaDROPS framework (`algo:adadrops`), correlation-test initialization, finite-time support stabilization (`fact:stable`), inactive-group dual norm bound (`lem:unorm_leq1`), global optimality (`thm:opt_AS`), and non-degenerate witness.
- [`Solvers.lean`](Papers/arxiv_2601_20697/Solvers.lean) — Section 5.1 Primal–Dual splitting (`eq:saddle-point`, `algo:primal-dual`), Chambolle–Pock identification, Sherman–Morrison–Woodbury matrix inversion, and global convergence.
- [`ADMM.lean`](Papers/arxiv_2601_20697/ADMM.lean) — Section 5.2 ADMM (`algo:admm`) with $O(1/N)$ ergodic convergence rate, Lyapunov boundedness, and pointwise residual/objective/dual-sequence convergence, Section 5.4 ADMM+AdaDROPS (`eq:ADMM_x`, `algo:admm-adadrops`) subspace-restricted Woodbury reduction, and joint solver witness.
- [`VarPro.lean`](Papers/arxiv_2601_20697/VarPro.lean) — Section 5.3 Hadamard overparameterization (`eq:Hadamard-Lx`, `eq:Guv`), Variable Projection bilevel dual problem (`eq:varpro:projected`, `eq:min_f`, `eq:three`), lower-level Woodbury equivalence (`eq:ogl:1`, `eq:ogl:2`), and upper-level gradient formula (`algo:standard:varpro`).

## Source-to-Lean Correspondence

| Paper Reference | Description | Lean Declaration(s) |
|---|---|---|
|  | Overlapping group LASSO objective & fidelity | `groupLassoObj`, `dataFidelity`, `overlappingGroupNorm` |
| , ,  | Lifted space $\mathbb{R}^p$, $L$, $J_t$, $\phi(k)$ | `LiftedIdx`, `groupOf`, `coordOf`, `liftedGroup`, `liftMatrix`, `liftOp`, `liftedGroupL12Norm` |
|  | Lifted $\ell_{1,2}$ subdifferential & chain rule | `mem_subdifferential_liftedGroupL12Norm_iff`, `subdifferential_overlappingGroupNorm_eq` |
| , , ,  | Active groups, extended supports & subspaces | `activeGroups`, `extCoordSupp`, `extGroupSupp`, `extLiftedCoordSupp`, `coordSubspace`, `coordProj`, `vecSupport_subset_extCoordSupp`, `vecSupport_liftOp_subset_extGroupSupp` |
| ,  | Effective lifting operator $\widehat{L}$ & full column rank | `effLiftOp`, `effLiftMatrix`, `effLiftMatrix_gram_posDef`, `liftOp_adjoint_eq_effLiftOp_adjoint_of_mem_subdiff` |
| , ,  | LASSO certificate $\beta^\star$ & OGN certificate $u^\dagger$ | `lassoCert`, `uHatMin`, `ognCert` |
| , ,  | LASSO screening, decomposition & nonoverlapping nondegeneracy | `lassoCert_screening`, `norm_sq_groupSlice_eq_lassoDiscarded`, `lassoCert_conservative_witness`, `norm_groupSlice_lassoCert_eq_of_pairwiseDisjoint`, `lassoCert_nondegenerate_iff_of_pairwiseDisjoint` |
| , , Appendix B | OGN certification, link bound & nonoverlapping case | `ognCert_adjoint_eq`, `ognCert_screening`, `norm_liftedBlock_ognCert_le`, `norm_liftedBlock_ognCert_eq_of_pairwiseDisjoint` |
|  | 3-group comparison of $u^\dagger_{J_2}$ and $w_2^{-1}\beta^\star_{G_2}$ | `exIneqGroups`, `exIneq_liftedBlock_ognCert_one`, `exIneq_strict_inequality`, `exIneq_typo_counterexample` |
| ,  | Restricted subproblem & AdaDROPS Options I/II | `restrictedDataOp`, `restrictedLiftOp`, `restrictedGroupLassoObj`, `AdaDropsOption`, `adaDropsNextSupport`, `IsAdaDropsTrajectory` |
| , ,  | Support stabilization, dual norm bound & global optimality | `adaDrops_support_stabilizes`, `uHatMin_inactive_norm_le_one`, `adaDrops_global_optimality`, `adaDrops_nondegenerate_witness` |
| , `main.tex:920-945` | KKT residual, FoGLASSO & Lee–Xing comparisons | `kktResidual`, `isMinOn_groupLassoObj_iff_kktResidual_eq_zero`, `foglasso_screening`, `leeXing_unconstrained_counterexample`, `leeXing_screening_repaired` |
| , , `main.tex:990-994` | Primal–Dual saddle point, Woodbury & convergence | `pdSaddleLagrangian`, `isPdSaddlePoint_iff`, `pdIter_eq_chambollePockIter`, `pdPrimalMatrix_inv_woodbury`, `pdIter_tendsto` |
| , `main.tex:1010-1041` | ADMM augmented Lagrangian, trajectory, ergodic rate & pointwise convergence | `admmObjAugLagrangian`, `admmIter_isInexactAdmmTraj`, `admmIter_ergodic_rate`, `admmIter_lyapunov_bounded`, `admmIter_pointwise_convergence` |
| , , , , ,  | Hadamard product, VarPro duality, gradient & Woodbury | `hadamardGroupProd`, `overlappingGroupNorm_eq_sInf_hadamard`, `varproProjectedFn_eq_varproDualObj_of_kkt`, `hasGradientAt_varproProjectedFn`, `varproSystemWoodbury_eq_primal`, `exists_varpro_witness` |
| , , `main.tex:1222-1226` | Restricted ADMM system, Woodbury & equivalence | `admmRestrictedMatrix_inv_woodbury`, `admmRestrictedSolve_eq_woodbury`, `admmAdaDropsStep_subproblem_equiv`, `exists_solvers_witness` |
| , ,  | Appendix A lifting & projection identities | `liftMatrix_transpose_mul_self`, `liftOp_injective`, `coordProj_extLifted_compl_comp_liftOp_coordProj`, `coordProj_extLifted_compl_coordProj_extGroup_of_mem_subdiff` |
| , , `fig:two_terms` | Appendix C discarded terms $T_1, T_2$ | `lassoDiscardedTerm1_single_overlap`, `lassoDiscardedTerm2_eq_inactive_sum`, `twoTermsExample_supports_and_terms` |

## Formalization Notes

Three minor source discrepancies in `main.tex` (`arXiv:2601.20697v1`) are recorded with formal counterexamples and repairs:

1. **Missing weight factor in `example:inequality` (`main.tex:596-601`):** The left-hand side of the displayed equation writes $\beta^\star_{G_2}$ instead of $\frac{1}{w_2}\beta^\star_{G_2}$, which fails at a global minimizer with `activeGroups = {0}` whenever $w_2 \neq 1$ and $\beta^\star_{G_2} \neq 0$ (`Papers.arxiv_2601_20697.exIneq_typo_counterexample`). The comparison in `prop:link_two` uses $\frac{1}{w_2}\beta^\star_{G_2}$ (`Papers.arxiv_2601_20697.exIneq_inv_weight_smul_groupSlice_one`), under which `Papers.arxiv_2601_20697.exIneq_strict_inequality` holds.
2. **Unconstrained minimization in Lee–Xing screening (`main.tex:936`):** Minimizing over all $u \in \mathbb{R}^p$ satisfying $\|u_{J_s}\| \le 1$ ($s \neq t$) without enforcing the active-group subdifferential constraints $u_{J_s} = x^\star_{G_s} / \|x^\star_{G_s}\|$ for active $s \neq t$ can produce values $< w_t$ even when $x^\star_{G_t} \neq 0$, as shown by the rational counterexample `Papers.arxiv_2601_20697.leeXing_unconstrained_counterexample`. Enforcing the active-group subdifferential constraints yields the sharp repaired rule `Papers.arxiv_2601_20697.leeXing_screening_repaired`.
3. **Swapped labels $T_1, T_2$ in  (`main.tex:1854-1856`):** Equation `(eq:two_terms)` swaps the labels $T_1$ and $T_2$ relative to  (`main.tex:473`) and the subsequent calculations in Appendix C (`main.tex:1871-1907`). Our definitions `lassoDiscardedTerm1` and `lassoDiscardedTerm2` follow  and `main.tex:1871-1907`.

## Source & Attribution

- **Title:** Adaptive Dimension Reduction for Overlapping Group Sparsity
- **Authors:** Yifan Bai, Clarice Poon, Jingwei Liang
- **Source:** [https://arxiv.org/abs/2601.20697](https://arxiv.org/abs/2601.20697) (`arXiv:2601.20697v1`, submitted 2026-01-28)
- **Original Copyright & License:** Copyright (c) 2026 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer (CC BY 4.0 §5):** The original work and this adaptation are provided as-is without warranties of any kind.
- **Adaptation & Non-Endorsement:** This directory is an AI-generated Lean 4 formalization and translation of the mathematical definitions, statements, and proofs from the source paper; no endorsement by the original authors is implied.
