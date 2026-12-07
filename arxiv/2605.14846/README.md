# Formalization of *Successive Convex Optimization for Transformer Encoder Model Predictive Control* (`arXiv:2605.14846v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

In `arXiv:2605.14846v2`, the authors resolved the dimensional, indexing, and typographical slips from `v1` in `\label{fun:Y}` (`root.tex` lines 269–272), `\label{fun:Pboundsup}` (`root.tex` line 460), Lemma 1 `\label{eq:softmax_lowerbnd}` (`root.tex` line 516), and the Stage-3 entrywise decomposition (`root.tex` lines 589–620). Minor leftover notation slips in `root.tex` (`V_K^\top` at line 595 vs. `W_V^\top`, and leftover transpose symbols `W_{L1}^\top` at line 684 and `W_{L1}^\top`, `b_{L2}^\top` at line 716 relative to `\label{fun:Y}` lines 269–272) are formalized according to the unambiguous `v2` definitions (`Defs.lean`, `Stage3AndSimplex.lean`, `CcpAlgorithm.lean`).

The substantive mathematical discrepancy below remains present in `arXiv:2605.14846v2` (`root.tex`), together with its Lean 4 sharp repair (`Stationarity.lean`) and counterexample (`ErrataCounterexamples.lean`):

### Stationarity vs. Local Optimality of Algorithm 1 Limit Points (`\label{sec:converge}`, `root.tex` lines 51, 686, 816, `arXiv:2605.14846v2`)

- **Source text**: The abstract (`root.tex` line 51), Section 5.4 (`root.tex` line 686), and Section 6 (`\label{sec:converge}`, `root.tex` line 816) state that the iteration of Algorithm 1 converges to a locally optimal solution of the nonconvex tracking control problem.
- **Note**: As is standard for convex-concave / majorization-minimization procedures on smooth nonconvex objectives, every cluster point $U^*$ of Algorithm 1 satisfies the first-order stationarity condition $\nabla F(U^*) = 0$ and globally minimizes the convex subproblem linearized at $U^*$, but need not be a local minimizer of $F$: when initialized at a strict local maximizer (or non-minimizing stationary point) $U^0$ of $F$, the tight-simplex convex majorizer $u \mapsto \tilde{F}(u; U^0)$ matches both the value and zero gradient of $F$ at $U^0$, so by convexity its global minimum is attained at $U^1 = U^0$ (uniquely when $\lambda > 0$), causing every Algorithm 1 trajectory from $U^0$ to remain fixed at $U^k = U^0$ for all $k$.
- **Formalization & Counterexample**: `CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster` in `Stationarity.lean` proves `fderiv ℝ (mpcCost θ Xp yRef uPrev lam) uStar = 0` at every cluster point $U^*$; `Papers.arxiv_2605_14846.siluConstTrajectory` and `Papers.arxiv_2605_14846.errata_stationary_not_localMin` in `ErrataCounterexamples.lean` construct an explicit `TfeWeights 2 1 1` instance (`siluDiffWeights` on `xpSilu` with $\lambda = 1/500 > 0$) where at $u = 0$ the convex majorizer `u ↦ ccpSubCost ... (tightIterate ... 0 u)` has `fderiv = 0` and global minimum on `Set.univ`, `siluConstTrajectory` is an Algorithm 1 `CcpTrajectory` satisfying `∀ k, traj.uSeq k = 0` (and every Algorithm 1 trajectory with `uSeq 0 = 0` satisfies `∀ k, uSeq k = 0`), yet `fderiv ℝ (mpcCost ...) 0 = 0` and `¬ IsLocalMin (mpcCost ...) 0`.

## Source & Attribution

- **Title**: *Successive convex optimization for transformer encoder model predictive control*
- **Author(s)**: Xingxiao Chen, Mark Cannon
- **Copyright**: Copyright © 2026 Xingxiao Chen, Mark Cannon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14846 (`arXiv:2605.14846v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of the two-tank plant dynamics, single-layer transformer encoder predictor (`\label{fun:Z1}`–`\label{fun:Y}` with $1/\sqrt{d_k}$ attention scaling and `NeuralNetwork.AffineLayer` / `NeuralNetwork.AttentionHead` carriers), three-stage difference-of-convex (DC) attention bounds, shifted-simplex uncertainty propagation, Algorithm 1 successive convex optimization scheme (`R = softmax(P / √d_k)`), convergence and first-order stationarity analysis, and two-tank benchmark witness of Xingxiao Chen and Mark Cannon (`root.tex`, `arXiv:2605.14846v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The first-order stationarity versus local optimality discrepancy in Section 6 (`\label{sec:converge}`, `root.tex` lines 51, 686, 816) is documented with the repaired stationarity theorem (`CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster`) and a compiling Lean 4 counterexample (`errata_stationary_not_localMin`) in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2605_14846/ErrataCounterexamples.lean).

## Module Architecture

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2605_14846/Defs.lean) | Sections 3–4 (`\label{sec:Overview}`, Table `\ref{tab:twotank}`, `\label{fun:Z1}`–`\label{fun:Y}`) | `TwoTankPlant`, `paperTwoTankPlant`, `TwoTankPlant.rollout`, `TfeWeights`, `embedZ1`, `embedZ1_castAdd_eq_eval`, `embedZ1_natAdd_eq_eval`, `attnLogits`, `rowSoftmax`, `attnOutput`, `scaledAttnScore`, `scaledAttnScore_eq_attentionHead_eval`, `TfeWeights.scaleQK`, `readoutY`, `readoutY_eq_eval`, `tfePredict`, `tfePredict_eq_eval`, `bestFitRatio` |
| [`Stage1.lean`](Papers/arxiv_2605_14846/Stage1.lean) | Section 5.1 (`\label{sec:stage1}`, fn. 1) | `inner_eq_quarter_norm_sq_sub`, `curvature_ge_one_of_dc_inner`, `polarization_achieves_unit_curvature`, `stage1P1`, `stage1P2`, `attnLogits_eq_stage1P1_sub_stage1P2`, `stage1PLower`, `stage1PUpper`, `stage1PUpper_sub_stage1PLower_le` |
| [`Stage2.lean`](Papers/arxiv_2605_14846/Stage2.lean) | Section 5.2 (`\label{sec:stage2}`, Lemma 1 `\label{lem:softmax_symmetry}`, Theorem 2 `\label{eq:softmax_bnds}`) | `logSumExp_tangent_le`, `logSumExp_sub_tangent_le`, `lseTangent`, `stage2RUpper`, `stage2RLower`, `stage2RLower_le_softmax`, `concaveOn_univ_stage2RLower`, `stage2_constraints_sufficient`, `stage2_constraints_iff_at_center`, `stage2RUpper_sub_stage2RLower_le`, `stage2MatRLower`, `stage2MatRUpper` |
| [`Stage3AndSimplex.lean`](Papers/arxiv_2605_14846/Stage3AndSimplex.lean) | Section 5.3–5.4 (`\label{sec:stage3}`, lines 641–680) | `stage3S1`, `stage3S2`, `attnOutput_eq_stage3S1_sub_stage3S2`, `stage3SLower`, `stage3SUpper`, `stage3SUpper_sub_stage3SLower_le`, `stdCornerSimplex`, `shiftedSimplex`, `simplexVertex`, `shiftedSimplex_eq_convexHull_vertices`, `convexOn_le_of_vertices`, `concaveOn_ge_of_vertices`, `shiftedSimplex_singleton`, `diam_shiftedSimplex_le` |
| [`CcpAlgorithm.lean`](Papers/arxiv_2605_14846/CcpAlgorithm.lean) | Section 5.4 & Algorithm 1 (`\label{alg:MCCPA}`, lines 688–763) | `deltaU`, `deltaU_coercive_sq`, `mpcCost`, `CcpVars`, `IsCcpFeasible`, `ccpSubCost`, `IsCcpFeasible.containments`, `IsCcpFeasible.mpcCost_le_ccpSubCost`, `ccpSubCost_eq_sup'_vertices`, `convex_isCcpFeasible`, `ccpSubCost_convex_strong`, `lam_norm_deltaU_sub_sq_le_of_isMinOn`, `singletonIterate` |
| [`TightMinimizer.lean`](Papers/arxiv_2605_14846/TightMinimizer.lean) | Algorithm 1 & Section 6 (`\label{alg:MCCPA}`, subproblem solvability) | `tightAlpha1`..`tightBeta3`, `tightIterate`, `tightIterate_feasible`, `ccpSubCost_tightIterate_le`, `continuous_tightIterate_prod`, `continuous_ccpSubCost_tightIterate_prod`, `exists_isMinOn_ccpSubproblem` |
| [`Convergence.lean`](Papers/arxiv_2605_14846/Convergence.lean) | Section 6 (`\label{sec:converge}`, lines 765–817) | `CcpTrajectory`, `exists_ccpTrajectory`, `CcpTrajectory.subCost_le_mpcCost`, `CcpTrajectory.mpcCost_succ_le_subCost`, `CcpTrajectory.antitone_subCost`, `CcpTrajectory.tendsto_subCost`, `CcpTrajectory.tendsto_subCost_succ_sub`, `CcpTrajectory.tendsto_uSeq_succ_sub`, `CcpTrajectory.tendsto_embedZ1_succ_sub`, `CcpTrajectory.tendsto_diam_tightSimplices`, `CcpTrajectory.bounded_uSeq`, `CcpTrajectory.exists_subseq_tendsto`, `CcpTrajectory.isMinOn_singletonIterate_at_cluster` |
| [`Stationarity.lean`](Papers/arxiv_2605_14846/Stationarity.lean) | Sections 6–7 (`\label{sec:converge}` line 816, `\label{sec:results}` lines 818–876) | `exists_ccpSubCost_tightIterate_sub_mpcCost_le_sq`, `CcpTrajectory.fderiv_mpcCost_eq_zero_at_cluster`, `benchmarkWeights`, `benchmarkXp`, `benchmarkYRef`, `benchmark_ccp_convergence_inhabited` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2605_14846/ErrataCounterexamples.lean) | Compiled source discrepancy (`## Formalization Notes`, line 816) | `siluDiffWeights`, `xpSilu`, `siluBranch`, `siluDiffWeights_predict`, `siluYRef`, `siluLam`, `isMinOn_siluSubproblem_singletonIterate`, `siluConstTrajectory`, `errata_stationary_not_localMin` |

## Upstream Carrier Reuse

- `PaperLib.NumericalAnalysis.Transformer.Attention`: `NeuralNetwork.AffineLayer`, `NeuralNetwork.AttentionHead`, `NeuralNetwork.attentionWeights`, `NeuralNetwork.fullMask` (bridged to `TfeWeights`, `embedZ1`, `queryMat`, `keyMat`, `valueMat`, `scaledAttnScore`, `readoutY`, and `tfePredict`).
- `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`: `Finset.logSumExp`, `Finset.softmax`, `Finset.softmax_pos`, `Finset.softmax_le_one`, `Finset.sum_softmax`, `Finset.log_softmax`, `Finset.sum_mul_sub_sum_mul_log_le_logSumExp`, `Finset.exp_logSumExp`.
- `PaperLib.Optimization.Control.StateRollout`: `Dynamics.stateRollout` (underlying `TwoTankPlant.rollout`).
- `Mathlib.Analysis.InnerProductSpace.PiL2`: `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m × Fin n)`.
- `Mathlib.Analysis.Convex.Strong`, `Mathlib.Analysis.Convex.Hull`, `Mathlib.Analysis.Convex.Jensen`: `StrongConvexOn`, `ConvexOn`, `ConcaveOn`, `convexHull ℝ`, `Finset.centerMass`.
