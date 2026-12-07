# SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative Perception

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and operational model equations of Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li, and Jianfeng Xu, *SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative Perception* (`arXiv:2609.34353v1`).

## Source & Attribution

- **Title**: *SemRD-V2X: Closure-Guided Communication with Bounded Inference for Cooperative Perception*
- **Author(s)**: Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li, Jianfeng Xu
- **Copyright**: Copyright © 2026 Hu Xu, Chun Li, Siyuan Qiu, Zeyan Li, Jianfeng Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.34353 (`arXiv:2609.34353v1`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, rate–distortion decompositions, bounded-depth monotonicity and stabilization theorems, support-selection guarantees, pointwise codec and Differentiable Inference Module (DIM) invariants, and training objective and analytical payload equations from `paper.tex` (`arXiv:2609.34353v1`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical benchmark evaluations (3-D detection AP on V2XSet and DAIR-V2X, trained checkpoint weights, and Tesla V100 timing sweeps in Section 4) are experimental measurements rather than mathematical theorems and are not formalized.

## Module Overview

| Source Section / Equation | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3.1 (`eq:contextual-closure`, `eq:closure-distortion`, irredundant core $A = \mathrm{Atom}(\mathcal{S})$) | [`ClosureCore.lean`](Papers/arxiv_2609_34353/ClosureCore.lean) | `contextualClosure`, `greedyCore`, `irredundantCore`, `closure_irredundantCore`, `not_mem_closure_erase_of_mem_irredundantCore`, `closureDistortion`, `closureDistortion_eq_zero_iff`, `closureDistortion_eq_zero_of_redundant`, `v2xExampleCore_eq` |
| Section 3.1 (`thm:core-rate`, `eq:core-rate`: $R_{\mathrm{V2X}}(D) = P_A R^{(A)}(D/P_A)$ and $R_{\mathrm{V2X}}(0) = P_A H(\pi_A)$) | [`CoreRateDistortion.lean`](Papers/arxiv_2609_34353/CoreRateDistortion.lean) | `v2xRateDistortionBits`, `coreMass`, `coreCondPMF`, `coreScaledRateDistortionBits`, `core_only_rate_decomposition`, `core_only_zero_distortion_rate`, `v2xExample_zero_distortion_rate` |
| Section 3.1 & Section 4.3 (`eq:depth-rate`, depth monotonicity, stabilization, restricted vocabulary, best-iterate envelope) | [`BoundedDepthRate.lean`](Papers/arxiv_2609_34353/BoundedDepthRate.lean) | `depthStepOp`, `depthCore`, `depthClosureDistortion`, `depthRateDistortionBits`, `depth_rate_decomposition`, `depth_zero_distortion_rate`, `coreScaledEntropy_mono`, `depth_zero_distortion_rate_anti`, `depth_zero_distortion_rate_zero`, `depthCore_eq_irredundantCore_of_ge`, `restricted_vocab_zero_distortion_rate`, `bestIterateEnvelope_mono` |
| Sections 3.2–3.3 (`eq:method_constraints` budget, `eq:method_score`, `eq:method_soft_mask`, `eq:method_hard_mask`, `eq:method_active_mask`) | [`SupportSelection.lean`](Papers/arxiv_2609_34353/SupportSelection.lean) | `PointwiseScorerMLP`, `spatialBudget`, `topKSupport`, `card_topKSupport`, `card_topKSupport_spatialBudget`, `hardMask`, `sum_hardMask`, `kthScore`, `gumbelSoftMask`, `gumbelSoftMask_ge_half_of_mem_topK`, `gumbelSoftMask_le_half_of_notMem_topK`, `activeMask` |
| Sections 3.2 & 3.4 (`eq:method_constraints` anchoring, `eq:method_codec`, `eq:method_dim`) | [`CodecAndInference.lean`](Papers/arxiv_2609_34353/CodecAndInference.lean) | `PointwiseCodec`, `pointwiseEncode`, `pointwiseCodecInit`, `pointwiseCodecInit_zero_of_mask_zero`, `one_sub_maskMul_pointwiseCodecInit`, `DIMParams`, `dimStep`, `concreteDimStep`, `dimIter`, `concreteDimIter`, `maskMul_dimIter_eq`, `dimIter_eq_init_add_refinement`, `dimIter_congr_ball`, `concreteDimIter_congr_ball` |
| Sections 3.5 & 4.2 (`eq:method_loss`, `eq:method_rate`, `eq:method_rec`, `eq:method_payload`, break-even goodput) | [`ObjectivesAndPayload.lean`](Papers/arxiv_2609_34353/ObjectivesAndPayload.lean) | `scoreSoftmaxWeight`, `scoreSoftmaxPMF`, `rateRegLoss`, `rateRegLoss_nonneg`, `rateRegLoss_le_rho`, `rateRegLoss_eq_rho_of_const`, `smoothL1`, `recDenominator`, `recLoss`, `totalLoss`, `analyticalFrameBytes`, `analyticalFrameBytes_lt_full`, `commTimeSec`, `breakEvenGoodput`, `comm_saving_gt_comp_iff` |
| Umbrella export | [`arxiv-2609.34353.lean`](Papers/arxiv_2609_34353/) | Re-exports all six formalization modules |
