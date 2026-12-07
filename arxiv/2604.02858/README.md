# Random Reshuffling-Based Distributed Nash Equilibrium Seeking (`arXiv:2604.02858v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **"Random Reshuffling-Based Distributed Nash Equilibrium Seeking"** by Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang, and Zheming Wang (`arXiv:2604.02858v2`, compiled source `autosam1.tex`), built on `Mathlib`, `TauCeti`, and `PaperLib`.

## Source & Attribution

- **Title**: *Random Reshuffling-Based Distributed Nash Equilibrium Seeking*
- **Author(s)**: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang, Zheming Wang
- **Copyright**: Copyright © 2026 Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang, Zheming Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.02858 (`arXiv:2604.02858v2`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope

- **Zero-`sorry` verification**: Verified with zero `sorry`, zero external megatheorems, and zero conjecture (`RH` / `GRH`) assumptions.
- **Complete `arXiv:2604.02858v2` mathematical coverage**: All compiled problem definitions, Assumptions 1–4, Algorithm 1, Lemmas 1–3, Theorems 1–2, Appendices A–D, and the Section 4.1 EV charging game model are formalized inside `namespace Papers.arxiv_2604_02858`.
- **Empirical simulation section (Section 4.1, Fig. 2)**: The paper reports numerical simulation trajectories over 30 Monte Carlo runs on a 20-player, 24-slot, 128-scenario EV charging game over a ring graph (`q = 0.9674`). The formalization verifies the exact Section 4.1 game formulation (`scenarioEvActionSet`, `scenarioEvCost`, `scenarioEvPseudoGrad`), ring-graph positive definiteness (`posDef_networkMatrix_ring20`), Nash equilibrium uniqueness (`existsUnique_nashEquilibrium_scenarioEv20`), and parameter feasibility (`scenarioEv20Params`), together with an exact simultaneous theorem-instantiation witness (`exists_nontrivial_theorem_instantiation`), while empirical floating-point simulation plots remain outside formal proof scope.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`ProblemSetup.lean`](Papers/arxiv_2604_02858/ProblemSetup.lean) | Finite-sum $n$-player game (`avgCost`, `unilateralCost`, `partialGrad`, `compPseudoGrad`, `pseudoGrad`), `projJoint`, VI/projection characterizations, Nash equilibrium existence & uniqueness |
| [`NetworkMatrix.lean`](Papers/arxiv_2604_02858/NetworkMatrix.lean) | Weighted Laplacian `Matrix.outLaplacian`, pinning diagonal `pinDiagMatrix`, `networkMatrix` ($H = L_{\mathcal{G}} \otimes I_N + \Delta$), `posDef_networkMatrix`, uniform contraction `‖I - w_k H‖ ≤ q < 1` |
| [`NetworkDisagreement.lean`](Papers/arxiv_2604_02858/NetworkDisagreement.lean) | Algorithm 1 (`partialInfoEpoch`, `partialInfoIterates`), local compact domains (`localActionSet`, `localConsensusManifold`, `localEstSet`), `alphaBarY`, Lemma 1 inner-loop boundedness |
| [`ProbabilisticFiltration.lean`](Papers/arxiv_2604_02858/ProbabilisticFiltration.lean) | Product uniform permutation measure `playerPermMeasure`, `epochFiltration`, `CanonProbSpace`, conditional-expectation disintegration, Lemma 3 (`deterministic_robbins_siegmund`) |
| [`PartialInfoEpochBound.lean`](Papers/arxiv_2604_02858/PartialInfoEpochBound.lean) | Prefix measurability & integrability (`partialInfoIteratesPrefix`), Lemma 2 consensus disagreement recursion, one-epoch action error contraction |
| [`ConstantStepConvergence.lean`](Papers/arxiv_2604_02858/ConstantStepConvergence.lean) | Constant-stepsize threshold `alphaBarP`, factor `constRhoX`, Theorem 1 finite-epoch decision & consensus bounds and $\mathcal{O}(\alpha^2)$ $\limsup$ neighborhood |
| [`DiminishingStepConvergence.lean`](Papers/arxiv_2604_02858/DiminishingStepConvergence.lean) | Diminishing-stepsize threshold `alphaBarD`, convolution vanishing & summability helpers, Theorem 2 exact mean-square Nash equilibrium & consensus convergence |
| [`NumericalGames.lean`](Papers/arxiv_2604_02858/NumericalGames.lean) | Section 4.1 EV charging game (`scenarioEvActionSet`, `scenarioEvCost`, `scenarioEvPseudoGrad`), 20-node ring graph `posDef_networkMatrix_ring20`, `evCharging1DCost`, `exists_nontrivial_joint_assumptions` |
| [`JointWitness.lean`](Papers/arxiv_2604_02858/JointWitness.lean) | Simultaneous non-degenerate instantiation (`exists_nontrivial_theorem_instantiation`) of NE uniqueness, Lemma 1, Lemma 2, Theorem 1, and Theorem 2 |
| [`../arxiv-2604.02858.lean`](Papers/arxiv_2604_02858/) | Public root module re-exporting all 9 `Papers.arxiv_2604_02858` modules |

## Paper-to-Formalization Correspondence (`arXiv:2604.02858v2`)

| Paper Item (`autosam1.tex`) | Formalized Lean 4 Declaration(s) (`Papers.arxiv_2604_02858.*`) |
| :--- | :--- |
| Finite-sum noncooperative game (`\eqref{problem}`, Sec. 2.1) | `avgCost`, `unilateralCost`, `GameTheory.IsNashEquilibriumOn`, `isNashEquilibriumOn_neg_avgCost_iff_vi`, `isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq` |
| Assumptions 1–3 & unique NE | `nonempty_jointActionSet`, `convex_jointActionSet`, `isCompact_jointActionSet`, `lipschitzOn_pseudoGrad_of_comp`, `existsUnique_nashEquilibrium` |
| Assumption 4 & network matrix $H$ (`\label{ass:communication}`, Sec. 3.1) | `Matrix.outLaplacian`, `pinDiagMatrix`, `networkMatrix`, `Matrix.supportDigraph`, `supportDigraph_toSimpleGraphInclusive_adj`, `posDef_networkMatrix`, `posDef_networkMatrix_of_connected_edges`, `norm_sub_smul_mat_le_of_eig`, `uniform_contraction_of_Icc` |
| Algorithm 1: RR with partial-decision information | `estSlice`, `disagreement`, `estPseudoGrad`, `partialInfoActionStepUnproj`, `partialInfoEstStep`, `partialInfoInnerStep`, `partialInfoInnerFold`, `partialInfoEpoch`, `partialInfoIterates` |
| Local domains $\Omega_R, \mathcal{C}_R, \mathcal{D}_{R,Y}$ (Sec. 3.2) | `localActionSet`, `localConsensusManifold`, `localEstSet`, `isCompact_localActionSet`, `isCompact_localEstSet` |
| Lemma 1 (`\label{cor:partial_inner_boundedness}`, App. A) | `alphaBarY`, `alphaBarY_pos`, `estPseudoGrad_norm_le_of_local`, `partialInfoEpoch_inner_boundedness`, `partialInfo_inner_boundedness` |
| Lemma 2 (`\label{lem:partial_consensus}`, App. B) | `consensusS`, `consensusCY`, `consensusSm`, `consensusTm`, `consensusRY`, `consensusDY`, `partialInfo_inner_disagreement_sum_le`, `partialInfo_canon_disagreement_recursion`, `partialInfo_const_disagreement_bound` |
| Theorem 1 (`\label{thm:partial_constant}`, App. C) | `alphaBarP`, `alphaBarP_pos`, `constRhoX`, `constRhoX_pos`, `constRhoX_lt_one`, `partialInfo_oneEpoch_action_contraction`, `partialInfo_constant_convergence` |
| Lemma 3 (`\label{lem:det_rs}`, Sec. 3.4) | `deterministic_robbins_siegmund`, `tendsto_zero_of_det_rs_contraction` |
| Theorem 2 (`\label{thm:partial_diminishing}`, App. D) | `alphaBarD`, `alphaBarD_pos`, `tendsto_zero_geom_conv_of_tendsto_zero`, `summable_mul_geom_conv`, `partialInfo_diminishing_convergence` |
| Section 4.1: Scenario-based EV charging game (`N=20, T=24, m=128`) | `scenarioEvActionSet`, `scenarioEvCost`, `scenarioEvAvgCost`, `scenarioEvPartialGrad`, `scenarioEvPseudoGrad`, `ringAdjMatrix`, `posDef_networkMatrix_ring20`, `existsUnique_nashEquilibrium_scenarioEv20`, `scenarioEv20Params` |
| Simultaneous non-degenerate joint instantiation | `evCharging1DCost`, `exists_nontrivial_joint_assumptions`, `exists_nontrivial_theorem_instantiation` |
