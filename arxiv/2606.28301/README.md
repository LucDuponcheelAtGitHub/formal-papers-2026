# VGB for Masked Diffusion Model (`arXiv:2606.28301v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, Markov-chain constructions, mixing-time bounds, momentum lifts, and first-leaf hitting-time speedup theorems from *VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and Sample Editing* (`arXiv:2606.28301v1`), inside `namespace Papers.arxiv_2606_28301`.

## Source & Attribution

- **Title**: *VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and Sample Editing*
- **Author(s)**: Kijung Jeon, Thuy-Duong Vuong, Molei Tao
- **Copyright**: Copyright © 2026 Kijung Jeon, Thuy-Duong Vuong, Molei Tao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28301 (`arXiv:2606.28301v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Axioms**: Every theorem, lemma, proposition, corollary, and erratum counterexample depends solely on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero axiomatized external theorems, and zero conjecture axioms.
- **Theoretical coverage and source discrepancies**: All compiled theoretical definitions, assumptions, lemmas, propositions, theorems, and corollaries of `arXiv:2606.28301v1` (`main/preliminaries.tex`, `main/main_results.tex`, `appendix/shared_setup_verifier_training.tex`, `appendix/aoar_vgb.tex`, `appendix/momentum_balanced_aoar_vgb.tex`, and `appendix/balanced_parallel_mdms.tex`) are formalized in `Papers.arxiv_2606_28301`. Four source discrepancies (E1–E4) identified during formalization are proved as explicit counterexamples/universal negations to the unguarded statements alongside full proofs of the sharp repaired theorems matching the paper's proofs and appendix hypotheses; see [Formalization Notes](#formalization-notes).
- **Empirical and algorithmic material excluded**: Empirical experiments, ablation studies, and task setups (`main/experiments.tex`, `main/discussions.tex`, `appendix/experimental_setting_supplementary_results.tex`), the heuristic neighborhood-shortlisting remark (`main/main_results.tex:58-62`), discrete sampling and verifier-training pseudocode (`alg:bon`, `alg:vgr`, `alg:mdm_vgb_sampler`, `alg:momentum_mdm_sampler`, `alg:momentum_mdm_transition`, `alg:momentum_balanced_mdm_transition`, `alg:aoar_verifier_training`), and explanatory diagrams/empirical figures (`fig:*`, `tab:baseline_taxonomy`) are outside the formalized mathematical theorems.

## Module Map

| File | Mathematical Content |
| :--- | :--- |
| `Papers/arxiv-2606.28301.lean` | Top-level barrel exporting all 21 modules below |
| `MaskedStates.lean` | Masked state space `Fin n → Option V`, reveal/re-mask updates, completion masses, `V*`, `π*`, AOAR & MDM Bellman/target identities, `s_{k,r}` |
| `MCRegression.lean` | Population MSE rollout regression optimality and `P`-a.e. uniqueness of `V*` over arbitrary measurable context spaces `X`, plus finite-context specialization |
| `AOARGraph.lean` | Single-site AOAR graph neighborhoods, terminal anchoring, plug-in tilted mass, conductance-kernel bridge lemmas |
| `PrimitiveAOAR.lean` | Primitive AOAR-VGB kernel, conductance representation, exact leaf law, `2^{-n}` leaf-mass dilution |
| `BalancedAOAR.lean` | Depth-rescaled balanced AOAR-VGB, directional masses, weighted-graph representation, `1/(2n)` canonical leaf mass |
| `GeometricAOAR.lean` | Geometric balanced AOAR-VGB weights, stationarity and exact leaf law, directional masses, small-`λ` log-moment expansion |
| `FixedOrderTrees.lean` | `κ`-multiplicative accuracy, fixed-order prefix trees `Z_ω`, root-avoiding cut conductance, sum-of-trees decomposition, `Z_+` closure |
| `SumGraphConductance.lean` | Sum-of-graphs conductance transfer, common-root repair, Erratum E1 `Fin 4` counterexample |
| `SpectralGapBridge.lean` | Lazy `Kernel.spectralGap` to `Matrix.absSpectralGap` bridge, active-support conductance sub-network restriction, conditional TV perturbation |
| `BalancedMixing.lean` | Tilted target leaf measure and polynomial Cheeger mixing bounds for canonical balanced AOAR-VGB |
| `GeometricMixing.lean` | Bounded-gate regularity (`0 < m ≤ 1 ≤ M`) and mixing stability / leaf mass / spectral gap / mixing-time guarantees for geometric balanced AOAR-VGB |
| `GeometricMixingErratum.lean` | Erratum E4 `n = 2` counterexample and universal negations when `m ≤ 1 ≤ M` is omitted |
| `MDMNeighborhoods.lean` | Admissible block neighborhoods, leaf-degree multiplier, and base local block weights |
| `GeometricMDM.lean` | Clean geometric balanced MDM-VGB Markov chain, weighted-graph stationarity, exact leaf law, directional masses |
| `BalancedMDM.lean` | Balanced parallel MDM-VGB (`λ = 0`), directional balance, and single-site AOAR specialization (`blockSizes = {1}`) |
| `MomentumLift.lean` | General flow-cancelled momentum lift `flowCancelledKernel`, categorical implementation, Markov property, equal-split stationarity |
| `MomentumErgodicity.lean` | Subtype restriction on closed finite subsets, irreducibility & unichain uniqueness (`0 ≤ χ ≤ 1`), sharp ergodicity (`0 < χ ≤ 1`, `2 ≤ n`), parity-grading obstructions |
| `MomentumStationarity.lean` | Concrete momentum stationarity specializations and Erratum E2 `bgMoveKernel` counterexamples (`χ = 0` at `n = 2`; `n = 1` at `χ = 1`) |
| `BirthDeathHitting.lean` | Depth processes, subharmonic/superharmonic hitting bounds, biased reflecting birth-death walk, `Θ_c(n^2)` no-momentum hitting times |
| `MomentumHitting.lean` | Directional near-balance `ass:directional_near_balance`, `O_{c,c_χ}(n)` momentum hitting, `Ω(n)` speedup, ratio & `κ`-accuracy criteria |
| `MainMomentumHitting.lean` | Repaired `λ = 0` `thm:main_momentum_hitting` and Erratum E3 `λ = 1, κ = 1` counterexample (`Δ ≥ 1/5` for all `n ≥ 3`) |

## Canonical Upstream Carriers

This formalization builds directly on canonical shared carriers and theorems from `Mathlib`, `TauCeti`, and `PaperLib`:
- Sequence and masked spaces: `Fin n → V` (`LeafSeq`), `Fin n → Option V` (`MaskedState`), `MaskedState n V × MomentumDir` (`LiftedState`).
- Conductance networks & reversibility: `ProbabilityTheory.IsConductanceNetwork`, `vertexConductance`, `totalConductance`, `conductanceKernel`, `conductanceMeasure`, `isReversible_conductanceKernel` (`PaperLib.Probability.RandomWalk.ElectricalNetwork.{Basic,Dirichlet}`).
- Lazy kernels, bottleneck conductance & mixing: `Kernel.lazyKernel`, `stdLazyKernel`, `conductanceRatio`, `bottleneckRatio`, `spectralGap`, `Matrix.absSpectralGap`, `IsReversible.cheeger_inequality`, `IsReversible.tvDist_stdLazyKernel_pow_le` (`PaperLib.Probability.MarkovChain.{LazyKernel,Conductance,CheegerMixing,FiniteMixing}`).
- Ergodicity & periodicity: `Kernel.IsIrreducible`, `Kernel.IsUnichain`, `Kernel.IsAperiodic`, `existsUnique_invariant_probabilityMeasure`, `MeasureTheory.tvDist` (`Mathlib`, `TauCeti.Probability.MarkovChain.{Period,ClosedClass}`, `PaperLib.Probability.MarkovChain.Unichain`).
- Hitting times: `Kernel.meanSetHittingTime`, `meanSetHittingTime_le_of_superharmonic`, `eq_meanSetHittingTime_of_finite` (`PaperLib.Probability.CoveringHittingTimes.MeanHitting`).

## Source Correspondence

### Main Text (`main/preliminaries.tex`, `main/main_results.tex`)

| Source Item | Location | Lean Declaration(s) (`Papers.arxiv_2606_28301.`) | Module |
| :--- | :--- | :--- | :--- |
| Preliminaries setup | `main/preliminaries.tex` (`main:sec:preliminaries`) | `LeafSeq`, `MaskedState`, `revealedSet`, `depth`, `compatCompletions`, `refMass`, `tiltedMass`, `normConst`, `idealValue`, `tiltedTarget`, `reachableStates` | `MaskedStates.lean` |
| `def:bg_aoar_edge_weights main` | `main/main_results.tex:11-20` | `bgEdgeWeight`, `bgMdmEdgeWeight` (`r = 1`) | `GeometricAOAR.lean`, `GeometricMDM.lean` |
| `def:main_geometric_balanced_mdm` | `main/main_results.tex:24-48` | `bgMdmEdgeWeight`, `bgMdmMoveKernel`, `bgMdmLazyKernel` | `GeometricMDM.lean` |
| `remark:parameter lambda` | `main/main_results.tex:51-53` | `bgEdgeWeight_zero_eq_balEdgeWeight`, `bg_aoar_directional_masses`, `bg_mdm_directional_masses` | `GeometricAOAR.lean`, `GeometricMDM.lean` |
| `ass:main_geometric_aoar_regular` | `main/main_results.tex:77-91` | `isMainGeometricAOARRegular` (repaired), `isUnbracketedGeometricAOARRegular` (literal; Erratum E4) | `GeometricMixing.lean` |
| `thm:main_exact_leaf_law` | `main/main_results.tex:96-106` | `main_exact_leaf_law`, `bg_mdm_hard_constraint` | `GeometricMDM.lean` |
| `thm:leaf mass probability` | `main/main_results.tex:110-117` | `leaf_mass_probability` (repaired), `not_leaf_mass_probability_without_unit_bracket` (Erratum E4) | `GeometricMixing.lean`, `GeometricMixingErratum.lean` |
| `thm:main_aoar_sampler_guarantee` | `main/main_results.tex:124-142` | `main_aoar_sampler_guarantee` (repaired), `not_main_aoar_sampler_guarantee_without_unit_bracket` (Erratum E4) | `GeometricMixing.lean`, `GeometricMixingErratum.lean` |
| `cor:mixing time main` | `main/main_results.tex:145-170` | `mixing_time_main` (repaired), `not_mixing_time_without_unit_bracket` (Erratum E4) | `GeometricMixing.lean`, `GeometricMixingErratum.lean` |
| `def:main_flow_cancelled_momentum` | `main/main_results.tex:196-220` | `flowCancelledKernel`, `flowCancelledSubtypeKernel` | `MomentumLift.lean`, `MomentumErgodicity.lean` |
| `thm:main_momentum_stationarity` | `main/main_results.tex:223-239` | `main_momentum_stationarity` (repaired `0 < χ ≤ 1, 2 ≤ n`), `bgMoveKernel_n2_chi0_not_isAperiodic_and_tvDist_ge`, `bgMoveKernel_n1_chi1_not_isAperiodic_and_tvDist_ge` (Erratum E2) | `MomentumStationarity.lean` |
| `thm:main_momentum_hitting` | `main/main_results.tex:241-260` | `main_momentum_hitting_balanced`, `main_momentum_hitting_balanced_of_kappa` (`λ = 0`), `main_momentum_hitting_lambda_pos_counterexample`, `main_momentum_hitting_lambda_one_no_O_inv_n` (Erratum E3) | `MainMomentumHitting.lean` |

### Appendix A–B (`appendix/shared_setup_verifier_training.tex`, `appendix/aoar_vgb.tex`)

| Source Item | Location | Lean Declaration(s) (`Papers.arxiv_2606_28301.`) | Module |
| :--- | :--- | :--- | :--- |
| `prop:mc_regression_recovers_value` | `appendix/shared_setup_verifier_training.tex:60-83` | `mc_regression_recovers_value`, `mc_regression_recovers_value_of_finite`, `mcRegressionLoss` | `MCRegression.lean` |
| `lem:aoar_partition` | `appendix/aoar_vgb.tex:50-60` | `aoar_partition_tiltedMass`, `aoar_partition_refMass`, `compatCompletions_revealSite_disjoint`, `biUnion_compatCompletions_revealSite` | `MaskedStates.lean` |
| `prop:aoar_bellman` | `appendix/aoar_vgb.tex:66-72` | `aoar_bellman` | `MaskedStates.lean` |
| `prop:aoar_exact_target_conditional` | `appendix/aoar_vgb.tex:86-92` | `aoar_exact_target_conditional` | `MaskedStates.lean` |
| `def:primitive_aoar_weights` | `appendix/aoar_vgb.tex:127-153` | `primLocalWeight`, `primMoveKernel`, `primLazyKernel` | `PrimitiveAOAR.lean` |
| `thm:primitive_weighted_graph` | `appendix/aoar_vgb.tex:161-181` | `primEdgeWeight`, `primitive_weighted_graph` | `PrimitiveAOAR.lean` |
| `cor:primitive_exact_stationary` | `appendix/aoar_vgb.tex:244-250` | `primitive_exact_stationary` | `PrimitiveAOAR.lean` |
| `prop:primitive_leaf_dilution` | `appendix/aoar_vgb.tex:274-284` | `primitive_leaf_dilution` | `PrimitiveAOAR.lean` |
| `def:balanced_aoar_weights` | `appendix/aoar_vgb.tex:311-341` | `balLocalWeight`, `balMoveKernel`, `balLazyKernel` | `BalancedAOAR.lean` |
| `prop:balanced_directional_masses` | `appendix/aoar_vgb.tex:345-361` | `balanced_directional_masses` | `BalancedAOAR.lean` |
| `rem:primitive_vs_balanced_directional_bias` | `appendix/aoar_vgb.tex:388-406` | `balanced_directional_masses` with `β_k = α_k = 1`, `primitive_leaf_dilution` | `BalancedAOAR.lean`, `PrimitiveAOAR.lean` |
| `thm:balanced_weighted_graph` | `appendix/aoar_vgb.tex:416-431` | `balEdgeWeight`, `balanced_weighted_graph` | `BalancedAOAR.lean` |
| `rem:balanced_gamma_zero` | `appendix/aoar_vgb.tex:504-509` | `balMoveKernel_eq_conductanceKernel` / `balLazyKernel` at `γ = 0` | `BalancedAOAR.lean` |
| `cor:balanced_exact_stationary` | `appendix/aoar_vgb.tex:513-524` | `balLayerCoeff`, `balanced_exact_stationary` | `BalancedAOAR.lean` |
| `cor:canonical_balanced_aoar` | `appendix/aoar_vgb.tex:546-560` | `canonical_balanced_aoar` | `BalancedAOAR.lean` |
| `ass:aoar_kappa_accuracy`, `eq:terminal_anchoring` | `appendix/aoar_vgb.tex:620-631` | `isTerminalAnchored`, `isKappaAccurate` | `AOARGraph.lean`, `FixedOrderTrees.lean` |
| `lem:fixed_order_conductance` | `appendix/aoar_vgb.tex:642-662` | `fixedOrderStationary_leaf_mass_ge`, `fixedOrder_conductanceRatio_ge_of_root_notMem`, `fixedOrder_bottleneckRatio_ge`, `fixed_order_conductance` | `FixedOrderTrees.lean` |
| `lem:sum_graph_conductance` | `appendix/aoar_vgb.tex:757-771` | `sum_graph_conductance_set`, `sum_graph_conductance_common_root`, `sum_graph_conductance_erratum_E1_counterexample`, `not_sum_graph_conductance_bottleneckRatio` (Erratum E1) | `SumGraphConductance.lean` |
| `prop:canonical_as_sum_of_trees` | `appendix/aoar_vgb.tex:797-804` | `canonical_as_sum_of_trees` | `FixedOrderTrees.lean` |
| `thm:canonical_balanced_mixing` | `appendix/aoar_vgb.tex:820-876` | `canonical_balanced_mixing` | `BalancedMixing.lean` |
| `def:bg_aoar_edge_weights` | `appendix/aoar_vgb.tex:1051-1069` | `bgEdgeWeight`, `bgLocalWeight`, `bgMoveKernel`, `bgLazyKernel` | `GeometricAOAR.lean` |
| `thm:bg_aoar_stationarity` | `appendix/aoar_vgb.tex:1124-1139` | `bg_aoar_stationarity` | `GeometricAOAR.lean` |
| `lem:bg_positive_support_closure` | `appendix/aoar_vgb.tex:1177-1201` | `bg_positive_support_closure` | `FixedOrderTrees.lean` |
| `ass:bg_gate_bounds` | `appendix/aoar_vgb.tex:1254-1273` | `isGateBounded` | `GeometricMixing.lean` |
| `thm:canonical_geometric_balanced_mixing` | `appendix/aoar_vgb.tex:1275-1349` | `canonical_geometric_balanced_mixing` | `GeometricMixing.lean` |
| `prop:bg_aoar_directional_masses` | `appendix/aoar_vgb.tex:1476-1512` | `bg_aoar_directional_masses` | `GeometricAOAR.lean` |
| `rem:bg_reference_target_mismatch` | `appendix/aoar_vgb.tex:1546-1566` | `bg_reference_target_mismatch` | `GeometricAOAR.lean` |
| `rem:bg_leaf_boundary_directional_masses` | `appendix/aoar_vgb.tex:1568-1581` | `bg_leaf_boundary_directional_masses` | `GeometricAOAR.lean` |
| `rem:bg_canonical_anchor` | `appendix/aoar_vgb.tex:1583-1657` | `bg_sCoeff_single_anchor`, `bg_canonical_anchor_small_lam` | `GeometricAOAR.lean` |

### Appendix C–D (`appendix/momentum_balanced_aoar_vgb.tex`, `appendix/balanced_parallel_mdms.tex`)

| Source Item | Location | Lean Declaration(s) (`Papers.arxiv_2606_28301.`) | Module |
| :--- | :--- | :--- | :--- |
| `def:flow_cancelled_momentum_kernel` | `appendix/momentum_balanced_aoar_vgb.tex:102-154` | `flowCancelledKernel`, `flowCancelledRow` | `MomentumLift.lean` |
| `rem:flow_cancelled_categorical_implementation` | `appendix/momentum_balanced_aoar_vgb.tex:158-194` | `flowCancelledKernel_categorical_weights` | `MomentumLift.lean` |
| `prop:flow_cancelled_markov` | `appendix/momentum_balanced_aoar_vgb.tex:269-272` | `isMarkovKernel_flowCancelledKernel`, `bal_aoar_momentum_stationarity` | `MomentumLift.lean`, `MomentumStationarity.lean` |
| `thm:flow_cancelled_stationary` | `appendix/momentum_balanced_aoar_vgb.tex:298-318` | `invariant_liftedMeasure_flowCancelledKernel`, `bal_aoar_momentum_stationarity` | `MomentumLift.lean`, `MomentumStationarity.lean` |
| `def:bg_aoar_momentum_kernel` | `appendix/momentum_balanced_aoar_vgb.tex:414-478` | `flowCancelledKernel` on `bgMoveKernel` | `MomentumLift.lean`, `MomentumStationarity.lean` |
| `thm:bg_aoar_momentum_stationarity` | `appendix/momentum_balanced_aoar_vgb.tex:480-496` | `bg_aoar_momentum_stationarity` | `MomentumStationarity.lean` |
| `def:depth_process` | `appendix/momentum_balanced_aoar_vgb.tex:546-558` | `depthProcess`, `liftedDepthProcess`, `meanLeafHittingTime`, `liftedMeanLeafHittingTime` | `BirthDeathHitting.lean` |
| `ass:directional_near_balance` | `appendix/momentum_balanced_aoar_vgb.tex:560-570` | `isDirectionalNearBalance`, `directionalImbalanceSup` | `MomentumHitting.lean` |
| `lem:biased_reflecting_walk_hitting` | `appendix/momentum_balanced_aoar_vgb.tex:578-613` | `biasedReflectingWalk`, `biasedReflectingWalk_meanSetHittingTime_eq`, `biasedReflectingWalk_meanSetHittingTime_theta` | `BirthDeathHitting.lean` |
| `prop:no_momentum_near_balance_quadratic` | `appendix/momentum_balanced_aoar_vgb.tex:687-693` | `no_momentum_near_balance_sandwich`, `no_momentum_near_balance_quadratic` | `BirthDeathHitting.lean` |
| `thm:robust_flow_cancelled_hitting` | `appendix/momentum_balanced_aoar_vgb.tex:711-743` | `robust_flow_cancelled_hitting`, `robust_flow_cancelled_hitting_linear`, `robust_flow_cancelled_hitting_isBigO` | `MomentumHitting.lean` |
| `cor:robust_depth_axis_speedup` | `appendix/momentum_balanced_aoar_vgb.tex:880-920` | `robust_depth_axis_speedup`, `robust_depth_axis_speedup_of_ge` | `MomentumHitting.lean` |
| `cor:ratio_form_robust_speedup` | `appendix/momentum_balanced_aoar_vgb.tex:926-948` | `ratio_form_robust_speedup`, `ratio_form_robust_speedup_of_add` | `MomentumHitting.lean` |
| `cor:kappa_for_linear_momentum` | `appendix/momentum_balanced_aoar_vgb.tex:958-980` | `balMoveKernel_kappa_ratio_bounds`, `kappa_for_linear_momentum`, `kappa_for_linear_momentum_of_add` | `MomentumHitting.lean` |
| `lem:balanced_mdm_partition` | `appendix/balanced_parallel_mdms.tex:56-67` | `balanced_mdm_partition_tiltedMass`, `balanced_mdm_partition_refMass`, `compatCompletions_revealBlock_disjoint`, `biUnion_compatCompletions_revealBlock` | `MaskedStates.lean` |
| `prop:balanced_mdm_bellman` | `appendix/balanced_parallel_mdms.tex:73-79` | `balanced_mdm_bellman` | `MaskedStates.lean` |
| `prop:balanced_mdm_exact_conditional` | `appendix/balanced_parallel_mdms.tex:92-100` | `balanced_mdm_exact_conditional` | `MaskedStates.lean` |
| `def:balanced_mdm_edge_weights` | `appendix/balanced_parallel_mdms.tex:135-154` | `mdmEdgeWeight` | `BalancedMDM.lean` |
| `def:balanced_mdm_local_weights` | `appendix/balanced_parallel_mdms.tex:159-196` | `mdmLocalFwdWeight`, `mdmLocalBwdWeight`, `mdmTotalWeight`, `mdmMoveKernel`, `mdmLazyKernel` | `MDMNeighborhoods.lean`, `BalancedMDM.lean` |
| `thm:balanced_mdm_weighted_graph` | `appendix/balanced_parallel_mdms.tex:198-209` | `balanced_mdm_weighted_graph` | `BalancedMDM.lean` |
| `prop:balanced_mdm_directional_balance` | `appendix/balanced_parallel_mdms.tex:238-249` | `balanced_mdm_directional_balance` | `BalancedMDM.lean` |
| `def:bg_mdm_edge_weights` | `appendix/balanced_parallel_mdms.tex:287-308` | `bgMdmEdgeWeight`, `bgMdmFwdWeight`, `bgMdmBwdWeight`, `bgMdmMoveKernel`, `bgMdmLazyKernel` | `GeometricMDM.lean` |
| `thm:bg_mdm_stationarity` | `appendix/balanced_parallel_mdms.tex:342-353` | `bg_mdm_stationarity` | `GeometricMDM.lean` |
| `prop:bg_mdm_directional_masses` | `appendix/balanced_parallel_mdms.tex:381-396` | `bg_mdm_directional_masses` | `GeometricMDM.lean` |
| `rem:bg_mdm_canonical_anchor` | `appendix/balanced_parallel_mdms.tex:416-427` | `bg_mdm_canonical_anchor` | `GeometricMDM.lean` |
| `def:generic_mdm_flow_cancelled_kernel`, `def:balanced_mdm_flow_cancelled_kernel` | `appendix/balanced_parallel_mdms.tex:490-537` | `flowCancelledKernel` on `bgMdmMoveKernel` and `mdmMoveKernel` | `MomentumLift.lean`, `MomentumStationarity.lean` |
| `prop:generic_mdm_momentum_markov`, `prop:balanced_mdm_momentum_markov` | `appendix/balanced_parallel_mdms.tex:539-543` | `bg_mdm_momentum_stationarity`, `bal_mdm_momentum_stationarity` | `MomentumStationarity.lean` |
| `thm:generic_mdm_momentum_stationarity`, `thm:balanced_mdm_momentum_stationarity` | `appendix/balanced_parallel_mdms.tex:556-571` | `bg_mdm_momentum_stationarity`, `bal_mdm_momentum_stationarity` | `MomentumStationarity.lean` |

## Formalization Notes

The items below document formal discrepancies found in `arXiv:2606.28301` (`arXiv:2606.28301v1`, *VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and Sample Editing*, Kijung Jeon, Thuy-Duong Vuong, Molei Tao). For each item, the Lean 4 formalization proves explicit counterexamples (and universal negations where stated) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the repaired theorem used downstream.

### Summary

1. **E1 (`lem:sum_graph_conductance`, `appendix/aoar_vgb.tex:757-795`)**: Global bottleneck conductance $\Phi_G \ge \min_r \Phi_{G_r}$ fails for sums of irreducible conductance networks; repaired via a shared root `x₀` avoiding cut condition (`sum_graph_conductance_common_root`).
2. **E2 (`thm:main_momentum_stationarity`, `main/main_results.tex:223-239`)**: Aperiodicity and total-variation convergence of `AOAR-VGB-Momentum` fail at $\chi = 0$ and at $n = 1$ due to a parity grading; repaired by requiring $0 < \chi \le 1$ and $2 \le n$.
3. **E3 (`thm:main_momentum_hitting`, `main/main_results.tex:241-260` vs. `appendix/momentum_balanced_aoar_vgb.tex:540`)**: The main-text statement omits the appendix hypothesis $\lambda = 0$, without which $\kappa = 1$ need not imply $O(1/n)$ directional imbalance; repaired at $\lambda = 0$.
4. **E4 (`ass:main_geometric_aoar_regular`, `main/main_results.tex:77-91` vs. `ass:bg_gate_bounds`, `appendix/aoar_vgb.tex:1254-1273`)**: The main-text assumption omits the unit bracket $m \le 1 \le M$, invalidating the leaf-mass, spectral-gap, and general-start mixing bounds; repaired by restoring $0 < m \le 1 \le M$.

---

### E1 — Sum-of-Graphs Conductance Transfer (`lem:sum_graph_conductance`)

- **Source location**: `appendix/aoar_vgb.tex:757-795` (`arXiv:2606.28301v1`).
- **Discrepancy**: The lemma asserts that for nonnegative symmetric weighted graphs $G_1, \dots, G_m$ on a shared vertex set with $G = \sum_{r=1}^m G_r$, $\Phi_G \ge \min_r \Phi_{G_r}$. While the per-set inequality $\Phi_G(A) \ge \min_r \Phi_{G_r}(A)$ holds for every fixed subset $A$ (`Papers.arxiv_2606_28301.sum_graph_conductance_set`), minimizing over $\{A : \mu_G(A) \le 1/2\}$ admits sets $A$ where $\mu_G(A) \le 1/2$ holds for the sum even though $\mu_{G_r}(A) > 1/2$ for some component $G_r$, so $\Phi_{G_r}(A)$ need not be $\ge \Phi_{G_r}$.
- **Counterexamples (`SumGraphConductance.lean`)**:
  - `Papers.arxiv_2606_28301.sum_graph_conductance_erratum_E1_counterexample`: constructs two irreducible `Fin 4` conductance networks `erratumE1Graph1` and `erratumE1Graph2` whose individual bottleneck ratios satisfy $\Phi_{G_1}, \Phi_{G_2} \ge 1/3$, whereas their sum has bottleneck ratio $\Phi_{G_1 + G_2} \le 1/102 < 1/3$ (attained on $\{0, 1\}$, which has stationary mass $1/2$ in the sum and $201/204 > 1/2$ in $G_1$).
  - `Papers.arxiv_2606_28301.not_sum_graph_conductance_bottleneckRatio`: universal negation of $\Phi_G \ge \min_r \Phi_{G_r}$ for $m \ge 1$ irreducible conductance networks on a finite state space.
- **Repair and downstream impact (`SumGraphConductance.lean`, `BalancedMixing.lean`, `GeometricMixing.lean`)**:
  - `Papers.arxiv_2606_28301.sum_graph_conductance_common_root` proves that if there is a shared vertex `x₀` such that every subset $A$ with $x_0 \notin A$ satisfies $c_{\min} \le \Phi_{G_r}(A)$ whenever $A$ has positive volume in $G_r$, then $c_{\min} \le \Phi_G$.
  - `Papers.arxiv_2606_28301.fixed_order_conductance` (`FixedOrderTrees.lean`) establishes this exact cut bound for every fixed-order prefix tree on subsets avoiding `rootState`, supplying the hypothesis for `Papers.arxiv_2606_28301.canonical_balanced_mixing` and `Papers.arxiv_2606_28301.canonical_geometric_balanced_mixing`.

### E2 — Aperiodicity and TV Convergence of `AOAR-VGB-Momentum` (`thm:main_momentum_stationarity`)

- **Source location**: `main/main_results.tex:223-239` (`arXiv:2606.28301v1`).
- **Discrepancy**: The theorem claims that `AOAR-VGB-Momentum` with parameter $\chi \in [0, 1]$ is ergodic and converges in total variation to its unique equal-split stationary distribution across the full range $\chi \in [0, 1]$ (with $n \ge 1$ implicit). In fact, while Markov property, irreducibility on the positive target support $Z_+(x)$, unichain uniqueness, equal-split stationarity, and exact leaf-conditioned target law hold for all $\chi \in [0, 1]$ and $n \ge 1$, every step flips the parity `(depth z + 1_{d = ↑}) mod 2` whenever $\chi = 0$ (no direction switching) or $n = 1$ (no interior state $0 < k(z) < n$). Thus the chain has period divisible by $2$, is not aperiodic, and remains at total-variation distance $\ge 1$ from stationarity for all $t$ when started from a state in $Z_+(x) \times \{\uparrow, \downarrow\}$.
- **Counterexamples (`MomentumStationarity.lean`, `MomentumErgodicity.lean`)**:
  - `Papers.arxiv_2606_28301.bgMoveKernel_n2_chi0_not_isAperiodic_and_tvDist_ge`: concrete `bgMoveKernel` instance on `n = 2, V = Bool, χ = 0, λ = 0` satisfying `isMainGeometricAOARRegular` with `κ = 1, m = 1, M = 1`; the restricted momentum chain `subK` is Markov, irreducible, and unichain with invariant equal-split probability measure `stat`, yet `¬ subK.IsAperiodic` and `1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat` for all `t`.
  - `Papers.arxiv_2606_28301.bgMoveKernel_n1_chi1_not_isAperiodic_and_tvDist_ge`: concrete `bgMoveKernel` instance on `n = 1, V = Bool, χ = 1, λ = 0` satisfying `isMainGeometricAOARRegular`, `IsMarkovKernel`, `IsIrreducible`, and `IsUnichain`, yet `¬ subK.IsAperiodic` and `1 ≤ tvDist ((subK ^ t) ∘ₘ Measure.dirac x₀) stat` for all `t`.
  - `Papers.arxiv_2606_28301.case1_n2_chi0_not_isAperiodic_and_tvDist_ge` and `Papers.arxiv_2606_28301.case1_n1_chi1_not_isAperiodic_and_tvDist_ge`: parallel parity-grading counterexamples for the uniform unit-step reversible chain (`unitStepConductance`).
- **Repair (`MomentumStationarity.lean`, `MomentumErgodicity.lean`)**:
  - `Papers.arxiv_2606_28301.main_momentum_stationarity` establishes Markov property, irreducibility, unichain uniqueness, equal-split stationarity, and leaf-conditioned target law for all `0 ≤ χ ≤ 1` and `1 ≤ n`, and proves `IsAperiodic` and `Tendsto (fun t ↦ tvDist ((subK ^ t) ∘ₘ ν) stat) atTop (𝓝 0)` for every initial probability distribution `ν` once `0 < χ ≤ 1` and `2 ≤ n` (mirroring the general abstract theorems `isAperiodic_flowCancelledSubtypeKernel` and `tendsto_tvDist_flowCancelledSubtypeKernel`).

### E3 — Missing $\lambda = 0$ Restriction in `thm:main_momentum_hitting`

- **Source location**: `main/main_results.tex:241-260` versus `appendix/momentum_balanced_aoar_vgb.tex:540` (`arXiv:2606.28301v1`).
- **Discrepancy**: In `appendix/momentum_balanced_aoar_vgb.tex:540`, the hitting-time speedup analysis fixes $\lambda = 0$ (canonical balanced AOAR-VGB), so multiplicative verifier accuracy $\kappa \le 1 + c_0 / n$ forces directional imbalance $\Delta \le c_0 / n$ (`cor:kappa_for_linear_momentum`). The main-text statement `thm:main_momentum_hitting` omits $\lambda = 0$ while still claiming that $\kappa = 1 + O(1/n)$ under `ass:main_geometric_aoar_regular` yields $\Delta = O(1/n)$ and linear hitting time. For $\lambda > 0$, backward edges carry the geometric gating factor $(r_i^\star)^\lambda$, which can remain bounded away from $1$ independently of $n$ even for an exact verifier ($\kappa = 1$).
- **Counterexamples (`MainMomentumHitting.lean`)**:
  - `Papers.arxiv_2606_28301.main_momentum_hitting_lambda_pos_counterexample`: for every $n \ge 3$ and `V = Bool`, with uniform `piRef`, reward `τ(y) = 3` if `y 1 = true` else `1`, exact verifier `vHat = idealValue piRef tau` (`κ = 1`, `1 ≤ vHat z ≤ 3` on all reachable states), `s_k = sCoeff n k 1`, and $\lambda = 1$, the depth-2 state `z₀` (`z₀ 0 = some true`, `z₀ 1 = some false`, `none` elsewhere) lies in `posSupport` and satisfies `fwdMass = 2/5`, `bwdMass = 3/5`, giving `directionalImbalanceSup ≥ 1/5`.
  - `Papers.arxiv_2606_28301.main_momentum_hitting_lambda_one_no_O_inv_n`: universal negation showing there is no constant $C > 0$ with $\Delta \le C / n$ uniformly for all $n \ge 3$ when $\lambda = 1$ and $\kappa = 1$ under `ass:main_geometric_aoar_regular`.
- **Repair (`MainMomentumHitting.lean`, `MomentumHitting.lean`)**:
  - At $\lambda = 0$, `Papers.arxiv_2606_28301.bgMoveKernel_zero_eq_balMoveKernel` identifies `bgMoveKernel` with canonical `balMoveKernel`, yielding `Papers.arxiv_2606_28301.main_momentum_hitting_balanced` and `Papers.arxiv_2606_28301.main_momentum_hitting_balanced_of_kappa` ($\Theta_c(n^2)$ no-momentum hitting, $O_{c,c_\chi}(n)$ momentum hitting, and $\Omega_{c,c_\chi}(n)$ speedup).

### E4 — Missing Unit Bracket $m \le 1 \le M$ in `ass:main_geometric_aoar_regular`

- **Source location**: `main/main_results.tex:77-91` versus `ass:bg_gate_bounds` at `appendix/aoar_vgb.tex:1254-1273` (`arXiv:2606.28301v1`).
- **Discrepancy**: In the appendix (`ass:bg_gate_bounds`, `appendix/aoar_vgb.tex:1263`), geometric verifier bounds require $0 < m \le 1 \le M$ together with $m \le \widehat V(x, z) \le M$ on non-leaf states $z \in Z_+(x)$. The main-text statement `ass:main_geometric_aoar_regular` (`main/main_results.tex:77-91`) omits $m \le 1 \le M$, stating only $0 < m \le \widehat V(x, z) \le M$. Because leaf-corrected boundary weights keep unit order while interior weights are gated by $\widehat V(x, p)^\lambda$, choosing $m = M = \varepsilon / 2 < 1$ causes interior conductance and stationary mass to vanish relative to leaves, breaking `thm:leaf mass probability`, `thm:main_aoar_sampler_guarantee`, and general-start `cor:mixing time main`.
- **Counterexamples (`GeometricMixingErratum.lean`)**:
  - `Papers.arxiv_2606_28301.main_geometric_aoar_regular_missing_unit_bracket_counterexample`: on `n = 2, V = Bool` with uniform `piRef`, reward `τ(y) = ε · 1_{y 0 = y 1}` (`0 < ε`, giving `m = M = ε / 2 < 1` for `0 < ε < 2`), exact verifier `vHat = idealValue piRef tau`, `κ = 1`, and `λ = 1`, we have `μ_BG(Y) = 1 / (ε + 2) ≤ 1 / 2`, `γ(P_BG) ≤ ε / 4`, and for any `0 < ε`, starting at `z₀ = embedLeaf (fun _ ↦ true)`, `T = 1` satisfies the claimed general-start threshold for small `ε` (e.g., `ε = 1 / 32`) while `(1 / 2) * tvDist ((P_BG ^ 1 z₀)[| Y]) π* = 1 / 2`.
  - Universal negations under `isUnbracketedGeometricAOARRegular` (without `m ≤ 1 ≤ M`): `Papers.arxiv_2606_28301.not_leaf_mass_probability_without_unit_bracket`, `Papers.arxiv_2606_28301.not_main_aoar_sampler_guarantee_without_unit_bracket`, and `Papers.arxiv_2606_28301.not_mixing_time_without_unit_bracket`.
- **Repair (`GeometricMixing.lean`)**:
  - Restoring `0 < m ≤ 1 ≤ M` (`isMainGeometricAOARRegular`, matching `isGateBounded`) yields `Papers.arxiv_2606_28301.leaf_mass_probability`, `Papers.arxiv_2606_28301.main_aoar_sampler_guarantee`, and `Papers.arxiv_2606_28301.mixing_time_main` via `Papers.arxiv_2606_28301.canonical_geometric_balanced_mixing`.
