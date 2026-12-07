# Distributed Learning with Selective State Space Models (`arXiv:2610.02659v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Distributed Learning with Selective State Space Models: Architecture-Aware
Convergence Analysis* (`arXiv:2610.02659v2`) inside `namespace Papers.arxiv_2610_02659`, proved
**entirely under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and no custom or literature axioms. The formalization covers every compiled mathematical
assumption, definition, lemma, theorem, and corollary in the paper (31 items across the main text
and appendices), the additional federated optimization and model-merging formulations of Appendices E
and F, and concrete single-layer, multi-layer, and asymptotic `IsBigO` joint non-vacuity witnesses
(`nonvacuous_single_layer_ssm_convergence`, `nonvacuous_multi_layer_ssm_convergence`, and
`nonvacuous_bigO_instances`) exhibiting strictly positive total-variation client heterogeneity
(`0 < heterogeneityTV`).

## Source & Attribution

- **Title**: *Distributed Learning with Selective State Space Models: Architecture-Aware Convergence Analysis*
- **Author(s)**: Adam Piaseczny, Md Kamran Chowdhury Shisher, Shiqiang Wang, Christopher G. Brinton
- **Copyright**: Copyright © 2026 Adam Piaseczny, Md Kamran Chowdhury Shisher, Shiqiang Wang, Christopher G. Brinton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.02659 (`arXiv:2610.02659v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical shared carriers**: Built directly over `Real.softplus`, `Matrix.l2OpNorm`,
  `Matrix.hadamard`, `gradient`, `EuclideanSpace`, `PiLp`, `MeasureTheory.Measure`,
  `MeasureTheory.tvDist`, `Asymptotics.IsBigOWith`, `Asymptotics.IsBigO`, and `geom_sum_eq`.
- **Empirical sections**: Section `sec:experiments` (`section_files/experiments.tex`) and
  Appendices `appendix:detailed_exp_setup` and `appendix:additional_experimental_results`
  (`appendix.tex`) report empirical benchmarks, datasets, and ablation plots rather than mathematical
  theorems or proofs. Figure `fig:overall_system_model` (`section_files/system_model.tex`) depicts
  the selective SSM architecture and distributed optimization setup formalized in `Defs.lean`.

## Formalization Notes

None.

## Module Map

- [`Papers/arxiv_2610_02659.lean`](Papers/arxiv_2610_02659/): Root export module importing all 17
  submodules under `Papers.arxiv_2610_02659`.
- `Papers/arxiv_2610_02659/Defs.lean`: Selective SSM parameter spaces (`SSMWeights`,
  `MultiLayerSSMWeights`), recurrent state/output dynamics (`ssmDelta`, `ssmBarA`, `ssmVecB`,
  `ssmBarB`, `ssmVecC`, `ssmHiddenState`, `ssmOutput`, `multiLayerOutput`, `multiLayerFinalOutput`),
  sequence/client/global objectives, stability sets (`ssmStabilitySet`, `multiLayerStabilitySet`),
  local neighborhoods, regularity/input/unbiasedness assumptions, total-variation heterogeneity
  (`totalVariationDist`, `mixtureMeasure`, `heterogeneityTV`), and federated trajectory dynamics
  (`trajectoryMeasure`, `fedAvgLocal`, `fedAvgGlobal`, `fedProxLocal`, `fedProxGlobal`).
- `Papers/arxiv_2610_02659/SingleLayerGradient.lean`: Single-layer gradient norm bound
  (`ssm_grad_bound`), neighborhood envelopes (`envMKDelta`, `envMKB`, `envMKW`, `envHR`, `envJR`,
  `ssmGradMomentConst`), and local Lipschitz continuity (`local_lipschitz_ssm_grad_bound`).
- `Papers/arxiv_2610_02659/StochasticOptimization.lean`: Total-variation integral coupling, mixture
  measures, gradient heterogeneity via TV distance, mini-batch unbiasedness and variance bounds,
  smooth descent lemma, and Carathéodory measurability helpers.
- `Papers/arxiv_2610_02659/FederatedEngine.lean`: Polymorphic Hilbert-space FedProx and FedAvg
  stationarity engine and `E = 1` equivalence (`fedProxGlobal_one_step_eq_fedAvg`,
  `fedProxLocal_one_step_eq_fedAvg`).
- `Papers/arxiv_2610_02659/SingleLayerSmoothness.lean`: Single-layer local Hessian/smoothness
  constant `ssmSmoothConst` and bound (`ssm_local_smoothness`), gradient moment bound
  (`ssm_fedavg_g_constant`), stochastic variance bound (`ssm_variance_bound`), and TV heterogeneity
  bound (`ssm_gamma_tv_bound`).
- `Papers/arxiv_2610_02659/MultiLayerGradient.lean`: Depth-`Q` selective SSM Jacobian recursion
  and multi-layer gradient norm bound (`ssm_multi_layer_grad_bound`).
- `Papers/arxiv_2610_02659/FederatedConvergence.lean`: Single-layer FedAvg (`fedavg_ssm_convergence`)
  and FedProx (`fedprox_ssm_convergence`, `fedprox_ssm_trajectory_contraction`) convergence theorems.
- `Papers/arxiv_2610_02659/MultiLayerEnvelopes.lean`: Multi-layer neighborhood envelopes, second-order
  sensitivity recursions (`mlTheta`, `mlForcingE`, `mlOmega`), `multiLayerSmoothConst`,
  `multiLayerGradMomentConst`, `multiLayerSigmaSq`, and `multiLayerGammaSq`.
- `Papers/arxiv_2610_02659/MultiLayerSecondOrder.lean`: Continuity and Fréchet-derivative bound
  (`norm_fderiv_grad_multiLayerSeqLoss_le`) for the multi-layer sequence loss gradient.
- `Papers/arxiv_2610_02659/MultiLayerSmoothness.lean`: Multi-layer local smoothness
  (`multilayer_local_smoothness`), gradient moment (`multilayer_ssm_fedavg_g_constant`), stochastic
  variance (`multilayer_ssm_variance_bound`), and TV heterogeneity (`multilayer_ssm_gamma_tv_bound`).
- `Papers/arxiv_2610_02659/MultiLayerConvergence.lean`: Multi-layer FedAvg
  (`multilayer_fedavg_ssm_convergence`), FedProx (`multilayer_fedprox_ssm_convergence`), and
  one-local-step (`E = 1`) corollaries (`single_layer_one_step_fedavg_convergence`,
  `single_layer_one_step_fedprox_convergence`, `multilayer_one_step_fedavg_convergence`,
  `multilayer_one_step_fedprox_convergence`).
- `Papers/arxiv_2610_02659/CommonLayerScaling.lean`: Polynomial single-layer envelope dominance,
  single-layer FedAvg/FedProx and `E = 1` asymptotic `IsBigO` rates
  (`supp_single_fedavg_isBigO`, `supp_single_fedprox_convergence_rate`,
  `distributed_learning_rate`).
- `Papers/arxiv_2610_02659/Extensions.lean`: Additional federated algorithms from Appendix E
  (SCAFFOLD, FedAdam, FedAlign, FedDyn, FedSAM, FedExP, DiLoCo), model-merging local loss control
  from Appendix F (`ssm_merging_local_loss_control`, `multilayer_ssm_merging_local_loss_control`),
  and the single-layer joint non-vacuity witness (`nonvacuous_single_layer_ssm_convergence`).
- `Papers/arxiv_2610_02659/MultiLayerScaling.lean`: Common-layer envelopes (`commonHatG`,
  `commonHatL`), layerwise and common-layer gradient scaling (`supp_common_gradient`,
  `supp_gradient_scaling_layerwise`, `supp_gradient_scaling_common`, `supp_gradient_scaling_*_isBigO`),
  and smoothness/depth scaling (`supp_common_smoothness`, `commonHat_depth_bounds`,
  `commonHat_depth_isBigO`).
- `Papers/arxiv_2610_02659/SupplementaryConvergence.lean`: Multi-layer FedAvg and FedProx
  convergence and `IsBigO` rates under common layer bounds (`supp_common_fedavg`,
  `supp_common_fedavg_isBigO`, `supp_common_fedprox`, `supp_common_fedprox_isBigO`).
- `Papers/arxiv_2610_02659/MultiLayerNonVacuity.lean`: Concrete depth-2 (`Q = 2, N = 2, D = 2`)
  joint non-vacuity witness (`nonvacuous_multi_layer_ssm_convergence`) inhabiting all multi-layer
  FedAvg, FedProx, and common-layer rate theorems with `0 < heterogeneityTV`.
- `Papers/arxiv_2610_02659/ScalingNonVacuity.lean`: Concrete non-degenerate inhabitants
  (`nvSingleLayerFedAvgInstance`, `nvMultiLayerGradInstance`, `nvMultiLayerCommonFedAvgInstance`,
  `nvMultiLayerCommonFedProxInstance`) for all four `Asymptotics.IsBigO` / `IsBigOWith` bundle
  structures (`nonvacuous_bigO_instances`) verifying strict RHS positivity and instantiated bounds.

## Source Correspondence

| Compiled TeX Label | Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| `sec:system_model`, `fig:overall_system_model` | `section_files/system_model.tex:1–91` | `SSMWeights`, `MultiLayerSSMWeights`, `ssmDelta`, `ssmBarA`, `ssmBarB`, `ssmHiddenState`, `ssmOutput`, `ssmSeqLoss`, `multiLayerSeqLoss`, `federatedGlobalObj`, `fedAvgGlobal`, `fedProxGlobal` (`Defs.lean`) |
| `def:ssm_stability` | `section_files/theoretical_analysis.tex:14–17` | `ssmStabilitySet` (`Defs.lean`) |
| `assum:lipschitz_cont_loss` | `section_files/theoretical_analysis.tex:19–25` | `OutputLossRegularityAt`, `SingleLayerLossRegularity`, `MultiLayerLossRegularity` (`Defs.lean`) |
| `assum:bounded_inputs` | `section_files/theoretical_analysis.tex:30–33` | `SeqTokenNormLe` (`Defs.lean`) |
| `thm:ssm_grad_bound` | `section_files/theoretical_analysis.tex:46–58`, `appendix.tex:8–228` | `ssmGradBound`, `ssm_grad_bound` (`SingleLayerGradient.lean`) |
| `def:r_local_neighborhood` | `section_files/theoretical_analysis.tex:77–78` | `localNeighborhood` (`Defs.lean`) |
| `assum:unbiased_stochastic_gradients` | `section_files/theoretical_analysis.tex:92–104` | `UnbiasedGradOn` (`Defs.lean`) |
| `lem:ssm_local_smoothness` | `section_files/theoretical_analysis.tex:118–132`, `appendix.tex:393–696` | `ssmSmoothConst`, `ssm_local_smoothness`, `federatedGlobalObj_ssm_smoothness` (`SingleLayerSmoothness.lean`) |
| `cor:supp_single_fedavg` | `section_files/theoretical_analysis.tex:147–158`, `appendix.tex:2588–2597` | `supp_single_fedavg_convergence_rate`, `supp_single_fedavg_isBigOWith`, `supp_single_fedavg_isBigO` (`CommonLayerScaling.lean`) |
| `lem:local_lipschit_SSM_grad_bound` | `appendix.tex:238–392` | `ssmGradMomentConst`, `local_lipschitz_ssm_grad_bound` (`SingleLayerGradient.lean`) |
| `lem:ssm_fedavg_g_constant` | `appendix.tex:703–752` | `ssm_seq_grad_le_ssmGradMomentConst`, `ssm_fedavg_g_constant` (`SingleLayerSmoothness.lean`) |
| `lem:ssm_variance_bound` | `appendix.tex:754–805` | `ssmSigmaSq`, `ssm_variance_bound` (`SingleLayerSmoothness.lean`) |
| `lem:ssm_gamma_tv_bound` | `appendix.tex:807–880` | `ssmGammaSq`, `ssm_gamma_tv_bound` (`SingleLayerSmoothness.lean`) |
| `thm:fedavg_ssm_convergence` | `appendix.tex:883–977` | `fedavg_ssm_convergence` (`FederatedConvergence.lean`) |
| `cor:fedprox_ssm_convergence` | `appendix.tex:987–1290` | `fedProxEffectiveRadius`, `ssmProxSmoothConst`, `fedprox_ssm_trajectory_contraction`, `fedprox_ssm_convergence` (`FederatedConvergence.lean`) |
| `assum:bounded_layer_inuts` | `appendix.tex:1350–1356` | `LayerTokenNormLe` (`Defs.lean`) |
| `def:multilayer_ssm_stability`, `eq:S_Q_gamma_delta`, `eq:rho_q` | `appendix.tex:1358–1371` | `multiLayerStabilitySet` (`Defs.lean`), `mlRho` (`MultiLayerGradient.lean`) |
| `thm:ssm_multi_layer_grad_bound` | `appendix.tex:1380–1760` | `multiLayerGradBound`, `norm_gradient_multiLayerSeqLoss_block_le`, `ssm_multi_layer_grad_bound` (`MultiLayerGradient.lean`) |
| `lem:multilayer_local_smoothness` | `appendix.tex:1829–2100` | `multiLayerSmoothConst`, `multilayer_local_smoothness`, `federatedGlobalObj_multilayer_smoothness` (`MultiLayerEnvelopes.lean`, `MultiLayerSecondOrder.lean`, `MultiLayerSmoothness.lean`) |
| `lem:multilayer_ssm_fedavg_g_constant` | `appendix.tex:2103–2152` | `multiLayerGradMomentConst`, `multilayer_ssm_fedavg_g_constant` (`MultiLayerSmoothness.lean`) |
| `lem:multilayer_ssm_variance_bound` | `appendix.tex:2154–2205` | `multiLayerSigmaSq`, `multilayer_ssm_variance_bound` (`MultiLayerSmoothness.lean`) |
| `lem:multilayer_ssm_gamma_tv_bound` | `appendix.tex:2207–2280` | `multiLayerGammaSq`, `multilayer_ssm_gamma_tv_bound` (`MultiLayerSmoothness.lean`) |
| `thm:multilayer_fedavg_ssm_convergence` | `appendix.tex:2284–2404` | `multilayer_fedavg_ssm_convergence` (`MultiLayerConvergence.lean`) |
| `thm:multilayer_fedprox_ssm_convergence` | `appendix.tex:2408–2572` | `multiLayerProxSmoothConst`, `multilayer_fedprox_ssm_trajectory_contraction`, `multilayer_fedprox_ssm_convergence` (`MultiLayerConvergence.lean`) |
| `cor:supp_single_fedprox` | `appendix.tex:2599–2620` | `supp_single_fedprox_convergence_rate` (`CommonLayerScaling.lean`) |
| `cor:supp_common_gradient` | `appendix.tex:2648–2668` | `commonHatG`, `supp_common_gradient_of_bounds`, `supp_common_gradient` (`MultiLayerScaling.lean`) |
| `cor:supp_gradient_scaling` | `appendix.tex:2670–2695` | `supp_gradient_scaling_layerwise`, `supp_gradient_scaling_common`, `supp_gradient_scaling_layerwise_isBigO`, `supp_gradient_scaling_common_isBigO`, `supp_gradient_scaling_cases_isBigO` (`MultiLayerScaling.lean`) |
| `cor:supp_common_smoothness` | `appendix.tex:2724–2779` | `commonHatL`, `supp_common_smoothness`, `commonHat_depth_bounds`, `commonHat_depth_isBigO` (`MultiLayerScaling.lean`) |
| `cor:supp_common_fedavg` | `appendix.tex:2781–2803` | `commonFedAvgRateConst`, `supp_common_fedavg`, `supp_common_fedavg_isBigOWith`, `supp_common_fedavg_isBigO` (`SupplementaryConvergence.lean`) |
| `cor:supp_common_fedprox` | `appendix.tex:2806–2846` | `commonFedProxRateConst`, `supp_common_fedprox`, `supp_common_fedprox_isBigOWith`, `supp_common_fedprox_isBigO` (`SupplementaryConvergence.lean`) |
| `cor:supp_one_local_step` | `appendix.tex:2850–2873` | `single_layer_one_step_fedavg_convergence`, `single_layer_one_step_fedprox_convergence`, `multilayer_one_step_fedavg_convergence`, `multilayer_one_step_fedprox_convergence` (`MultiLayerConvergence.lean`) |
| `cor:distributed_learning_rate` | `appendix.tex:2874–2887` | `distributed_learning_rate` (`CommonLayerScaling.lean`) |
| `appendix:additonal_distributed_learning_frameworks` | `appendix.tex:2888–3064` | `scaffoldDirection`, `fedAdamPseudoGrad`, `fedAdamServerStep`, `fedAlignAgg`, `fedDynLocal`, `fedDynServerUpdate`, `fedSAMLocal`, `fedExPServerUpdate`, `diLoCoServerStep` (`Extensions.lean`) |
| `appendix:model_mergin_discussion`, `eq:ssm_merging_local_loss_control`, `eq:multilayer_ssm_merging_local_loss_control` | `appendix.tex:3065–3121` | `taskVector`, `weightedMerge`, `taskArithmeticMerge`, `ssm_merging_local_loss_control`, `taskArithmeticMerge_loss_bound`, `multilayer_ssm_merging_local_loss_control` (`Extensions.lean`) |
| Joint non-vacuity witnesses | — | `nonvacuous_single_layer_ssm_convergence` (`Extensions.lean`), `nonvacuous_multi_layer_ssm_convergence` (`MultiLayerNonVacuity.lean`), `nvSingleLayerFedAvgInstance`, `nvMultiLayerGradInstance`, `nvMultiLayerCommonFedAvgInstance`, `nvMultiLayerCommonFedProxInstance`, `nonvacuous_bigO_instances` (`ScalingNonVacuity.lean`) |
