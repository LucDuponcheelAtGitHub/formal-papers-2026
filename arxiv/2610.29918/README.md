# Preventing Model Extraction in Contextual Linear Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Preventing Model Extraction in Contextual Linear Optimization* (`arXiv:2610.29918v1`).

## Source & Attribution

- **Title**: *Preventing Model Extraction in Contextual Linear Optimization*
- **Author(s)**: Adam N. Elmachtoub, Tianyi Lin, Wenxuan Liu
- **Copyright**: Copyright © 2026 Adam N. Elmachtoub, Tianyi Lin, Wenxuan Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29918 (`arXiv:2610.29918v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The formalization models contextual linear optimization over compact, full-dimensional, irredundant H-polytopes $S = \{w \in \mathbb{R}^n : A w \le b\}$ with linear cost predictors $c = P^{DM} x$ ($P^{DM} \in \mathbb{R}^{n \times d}$, $\operatorname{rank}(P^{DM}) = n$, $n \ge 2$). It covers:

1. **Model formulation & classification reduction**: optimal solution sets $W^\star(c)$, tie-broken vertex selectors $w^\star(c)$, extended angular prediction loss $L_{\mathrm{pred}}(P^a, P^{DM}, x)$, and equivalence between $n$-class classification on the standard simplex and contextual linear optimization.
2. **Polyhedral normal-cone geometry**: unique-optimality interior characterization of $\mathrm{cone}(w)$, polycone representation, facet-ray intersections $\bigcap_{w \in \mathcal{C}_i} \mathrm{cone}(w) = \mathbb{R}_+ r_i$, neighbor-cone boundary covering, and positivity of polytope constants $\ell_e, L_e, \eta_S$.
3. **Loss calibration & identifiability**: inverse feasibility losses, all-or-none calibration invariance, hypercube impossibility, global and restricted-region identifiability under dependent facet normals, candidate subspace $\mathcal{P}_c(P^a)$ one-dimensionality, and the projection-matrix linear-system diagnostic.
4. **Inverse optimization losses & ADMM**: suboptimality loss with LP dual reformulation and entry-sum scale normalization, distance loss and its $\epsilon$-optimality-gap relaxation (duality, antitonicity, Lipschitz continuity, $\epsilon \downarrow 0$ limit, cluster-point optimality), and CaVE loss with active-normal sphere reformulation, consensus equivalence, augmented Lagrangian, ADMM updates, and Fréchet gradients.
5. **Adaptive boundary sampling attack & convergence**: finite termination bound $(1 + \frac{2RL_e}{\Delta})^{nd}$, near-boundary exposure of misalignment, Uniform and Boundary Sampling constructions and query count $(d - n + 1)(m + \sum_w |I_w|)$, facet-ray alignment, global parameter recovery $P^a_{M(\Delta),\Delta} \to P^{DM} / \|P^{DM}\|_F$, restricted-region convergence, and coupled schedules $M(\Delta) = \max\{1, \Delta^{-1/2}\}$.
6. **Perturbation defenses & security-regret trade-off**: prediction perturbation baseline, measurable tie-broken selectors, cached decision perturbation over neighboring cones, linear expected regret bound $L_e \epsilon \mathbb{E}_{x \sim Q}[\|P^{DM} x\|]$, pointwise angular security lower bound $\psi(x) + \phi(x)$, sufficient optimality-gap fitting condition, expected security lower bound $B_\epsilon(Q)$, and monotonicity in $\epsilon$.

## Module Architecture

- [Papers/arxiv-2610.29918.lean](Papers/arxiv_2610_29918/): Root umbrella module re-exporting all eight submodules.
- [Model.lean](Papers/arxiv_2610_29918/Model.lean): `LinearPolytope`, `IsIrredundantCompactPolytope`, `optSet`, `optVal`, `IsOptimalVertexSelector`, `normalConeVertex`, `activeFacets`, `facetVertices`, `maxActiveCount`, `neighborVertices`, `angularDistToCone`, `extAngle`, `predLoss`, `empPredLoss`, `simplexSet`, `prop_generalize_classification`.
- [PolytopeGeometry.lean](Papers/arxiv_2610_29918/PolytopeGeometry.lean): `mem_interior_normalConeVertex_iff`, `closure_interior_normalConeVertex`, `normalConeVertex_inter_neg_eq_singleton_zero`, `facet_eq_optSet_inwardNormal`, `iInter_normalConeVertex_facetVertices`, `normalConeVertex_eq_polycone`, `span_inwardNormal_activeFacets_eq_top`, `minVertexDist`, `maxVertexDiam`, `etaS`, `neighborVertices_nonempty`, `frontier_normalConeVertex_subset_biUnion_neighborVertices`, `exists_frontier_normalConeVertex_angle_lt_pi_div_two`.
- [LossCalibration.lean](Papers/arxiv_2610_29918/LossCalibration.lean): `invFeasibleSet`, `IsInvFeasibilityLoss`, `CalibratesPredLoss`, `lem_invariant_calibration_all_or_none`, `lem_invariant_calibration_hypercube`, `HasDependentFacetNormalsOn`, `HasDependentFacetNormals`, `thm_loss_cali_cond`, `thm_loss_cali_cond_calibrates`, `prop_edge_sample`, `candidateSpace`, `prop_one_dim_suff_condition`, `coro_calibrate_condition_DM`, `mem_candidateSpace_iff_proj_mul_eq_zero`, `lem_restricted_identifiability`.
- [InverseOptimization.lean](Papers/arxiv_2610_29918/InverseOptimization.lean): `suboptLoss`, `empSuboptLoss`, `suboptLoss_eq_sInf_dual`, `empSuboptLoss_eq_sInf_dual`, `isInvFeasibilityLoss_empSuboptLoss`, `exists_pos_smul_sum_entries_ge_one_or_le_neg_one`, `distLoss`, `empDistLoss`, `isInvFeasibilityLoss_empDistLoss`, `relaxedDistLoss`, `relaxedEmpDistLoss`, `relaxedDistLoss_eq_primal`, `relaxedEmpDistLoss_zero`, `relaxedEmpDistLoss_antitone`, `continuous_relaxedEmpDistLoss`, `tendsto_relaxedEmpDistLoss_at_zero`, `clusterPoint_minimizers_relaxedEmpDistLoss`, `caveLoss`, `empCaveLoss`, `isInvFeasibilityLoss_empCaveLoss`, `caveLoss_eq_sInf_activeNormals`, `caveSingle_eq_caveConsensus_iff`, `caveAugLag`, `IsADMMStep`, `IsADMMGradStep`, `hasFDerivAt_caveSummand`, `hasFDerivAt_caveSummand_lam`.
- [Defense.lean](Papers/arxiv_2610_29918/Defense.lean): `ppdmResponseMeasure`, `exists_measurable_isOptimalVertexSelector`, `candidateSet`, `NonemptyVertexSubset`, `CacheSpace`, `cacheMeasure`, `decisionDefense`, `regret`, `prop_DM_regret`, `coneBoundaryMargin`, `thm_DM_def_BS_pointwise`, `thm_DM_def_BS_ge_eps`, `perturbedCostSet`, `thm_DM_def_BS_pointwise_decisionDefense`, `thm_DM_def_BS_ge_eps_decisionDefense`, `thm_DM_def_BS_fitting_condition`, `thm_DM_def_BS_fitting_condition_decisionDefense`, `defenseLowerBound`, `defenseLowerBound_mono`, `thm_DM_def_BS_expected`.
- [AttackConvergence.lean](Papers/arxiv_2610_29918/AttackConvergence.lean): `IsAttackRun`, `IsAttackTrajectory`, `prop_adv_algo_stop`, `existsUnique_attackRun_of_trajectory`, `misalignedSet`, `IsNearBoundaryContext`, `lem_boundary_provide_acc_info`, `prop_info_near_boundary`, `unifSamplingStepMeasure`, `colsToMatrix`, `BoundarySamplingCall`, `exists_boundarySamplingCall`.
- [BoundarySampling.lean](Papers/arxiv_2610_29918/BoundarySampling.lean): `nearBoundaryDir_mem_interior_and_ne_zero`, `nearBoundaryQuery_image_eq`, `nearBoundaryQuery_image_mem_interior_normalConeVertex`, `tendsto_nearBoundaryDir_unit`, `nearBoundaryQuery_gap_ge`, `norm_nearBoundaryQuery_sub_xBar_le`, `lem_sample_error_edge`, `rank_eq_of_map_inwardNormal`, `lem_sample_global_error`, `attackStoppingTime`, `attackOutput`, `attackStoppingTime_spec`, `lem_restricted_boundary_sampling_convergence`, `thm_sample_global_error`, `thm_sample_global_error_informal`, `eventually_stopping_of_tendsto_mul_zero`, `defaultProximitySchedule`, `defaultProximitySchedule_spec`.
- [Witnesses.lean](Papers/arxiv_2610_29918/Witnesses.lean): `optSet_closedUnitBall`, `hypercubePolytope`, `knapsackPolytope`, `irredundantKnapsackPolytope`, `syntheticKnapsackPolytope`, `kuaiRandPolytope`, `coneBoundaryMargin_pos_of_mem_interior`, `witness_loss_calibration_and_diagnostic`, `witness_regret_and_security_expected`, `witness_sample_global_error`.

## Source Correspondence

| Source label (`arXiv:2610.29918v1`) | Lean declaration(s) |
|:--- |:--- |
| `eq:contextOpt` (`sec/model.tex:4`) | `optSet`, `optVal`, `IsOptimalVertexSelector` |
| `def:prediction` (`sec/model.tex:12`) | `extAngle`, `predLoss`, `empPredLoss` |
| `prop:generalize-classification` (`sec/model.tex:16`) | `simplexSet`, `prop_generalize_classification` |
| Inverse feasibility loss (`sec/attacker.tex:10`) | `invFeasibleSet`, `IsInvFeasibilityLoss` |
| `def:vulnerable-condition` (`sec/attacker.tex:14`) | `CalibratesPredLoss` |
| `lem:invariant-calibration` (`sec/attacker.tex:18`) | `lem_invariant_calibration_all_or_none`, `lem_invariant_calibration_hypercube` |
| `assumption:main` (`sec/attacker.tex:22`) | `HasDependentFacetNormals` |
| `thm:loss-cali-cond` (`sec/attacker.tex:25`) | `thm_loss_cali_cond`, `thm_loss_cali_cond_calibrates` |
| `prop:edge-sample` (`sec/attacker.tex:30`) | `prop_edge_sample` |
| `algo:attack` (`sec/attacker.tex:37`) | `IsAttackRun`, `IsAttackTrajectory`, `attackStoppingTime`, `attackOutput` |
| `prop:adv-algo-stop` (`sec/attacker.tex:53`) | `prop_adv_algo_stop` |
| `eq:subopt-reform` (`sec/attacker.tex:59`) | `empSuboptLoss`, `suboptLoss_eq_sInf_dual`, `empSuboptLoss_eq_sInf_dual`, `isInvFeasibilityLoss_empSuboptLoss` |
| `prop:info-near-boundary` (`sec/attacker.tex:73`) | `misalignedSet`, `IsNearBoundaryContext`, `prop_info_near_boundary` |
| `thm:sample-global-error-informal` (`sec/attacker.tex:79`) | `thm_sample_global_error_informal` |
| `algo:PPDM-strategy` (`sec/defender.tex:4`) | `ppdmResponseMeasure` |
| `algo:DM-strategy` (`sec/defender.tex:14`) | `candidateSet`, `CacheSpace`, `cacheMeasure`, `decisionDefense` |
| `prop:DM-regret` (`sec/defender.tex:38`) | `regret`, `prop_DM_regret` |
| `thm:DM-def-BS`, `eq:fitting-condition` (`sec/defender.tex:54`) | `coneBoundaryMargin`, `thm_DM_def_BS_pointwise_decisionDefense`, `thm_DM_def_BS_fitting_condition_decisionDefense`, `defenseLowerBound`, `defenseLowerBound_mono`, `thm_DM_def_BS_expected` |
| `prop:1-dim-suff-condition` (`sec/app.tex:14`) | `candidateSpace`, `prop_one_dim_suff_condition` |
| `coro:calibrate-condition-DM` (`sec/app.tex:19`) | `coro_calibrate_condition_DM`, `mem_candidateSpace_iff_proj_mul_eq_zero` |
| `eq:dist-loss` & relaxation (`sec/app.tex:43`) | `distLoss`, `empDistLoss`, `isInvFeasibilityLoss_empDistLoss`, `relaxedEmpDistLoss`, `relaxedEmpDistLoss_zero`, `continuous_relaxedEmpDistLoss`, `tendsto_relaxedEmpDistLoss_at_zero`, `clusterPoint_minimizers_relaxedEmpDistLoss` |
| `eq:loss`, `eq:loss-reformulation1`, `eq:loss-reformulation2`, `algo:ADMM` (`sec/app.tex:70,120`) | `caveLoss`, `empCaveLoss`, `isInvFeasibilityLoss_empCaveLoss`, `caveLoss_eq_sInf_activeNormals`, `caveSingle_eq_caveConsensus_iff`, `IsADMMStep`, `IsADMMGradStep`, `hasFDerivAt_caveSummand`, `hasFDerivAt_caveSummand_lam` |
| `thm:sample-global-error`, `eq:stopping` (`sec/app.tex:207,211`) | `thm_sample_global_error`, `defaultProximitySchedule`, `defaultProximitySchedule_spec` |
| `algo:unif-sampling`, `algo:edge-sampling` (`sec/app.tex:217,231,373`) | `unifSamplingStepMeasure`, `BoundarySamplingCall`, `BoundarySamplingCall.length_toList` |
| `lem:1-dim-suff-condition-restrict-region` (`sec/app.tex:257`) | `lem_restricted_identifiability` |
| `lem:restricted-boundary-sampling-convergence` (`sec/app.tex:263`) | `lem_restricted_boundary_sampling_convergence` |
| `eq:knapsack-prob`, KuaiRand-1K (`sec/app.tex:270,290`) | `knapsackPolytope`, `syntheticKnapsackPolytope`, `kuaiRandPolytope` |
| `lem:boundary-provide-acc-info` (`sec/app-proof.tex:86`) | `lem_boundary_provide_acc_info` |
| `lem:sample-error-edge` (`sec/app-proof.tex:177`) | `lem_sample_error_edge` |
| `lem:sample-global-error` (`sec/app-proof.tex:201`) | `lem_sample_global_error` |

## Scope

All definitions, propositions, lemmas, theorems, corollaries, and algorithmic specifications in the compiled source of `arXiv:2610.29918v1` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms. Non-theorem empirical experiments, runtime timings, and synthetic/real-data plots in Section 5 (`sec/exp.tex`) and Appendices A.4–A.5 (`sec/app.tex`) are outside formal proof scope, whereas their underlying feasible sets (`syntheticKnapsackPolytope`, `kuaiRandPolytope`) and joint non-vacuity witnesses (`witness_loss_calibration_and_diagnostic`, `witness_regret_and_security_expected`, `witness_sample_global_error`) are explicitly constructed and proved in `Witnesses.lean`.
