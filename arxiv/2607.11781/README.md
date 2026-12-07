# Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked Beamforming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Changhao He, Xiaojuan Zhang
- **Preprint**: `arXiv:2607.11781v1` (https://arxiv.org/abs/2607.11781)

## Source & Attribution

- **Title**: *Visibility-Region Coupling in XL-MIMO AGV Fleets: Triple-Role Modeling and Masked Beamforming*
- **Author(s)**: Changhao He, Xiaojuan Zhang
- **Copyright**: Copyright © 2026 Changhao He, Xiaojuan Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11781 (`arXiv:2607.11781v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

This directory formalizes the mathematical model, two-timescale beamforming framework, and
structural theorems of `arXiv:2607.11781v1` (Sections II–III, Equations (1)–(14), and
**Proposition 1**) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Section IV of the paper consists of numerical simulation plots and empirical comparisons in a
smart-port container terminal and contains no additional mathematical theorems or propositions.

All spatial coordinates are modeled on `EuclideanSpace ℝ (Fin 3)`, all sub-array and full-array
complex channel and beamforming vectors are modeled on the complex inner product spaces
`EuclideanSpace ℂ (Fin M_s)` and `EuclideanSpace ℂ (Fin S × Fin M_s)`, WMMSE covariance operators
are represented and inverted on `Matrix (Fin S × Fin M_s) (Fin S × Fin M_s) ℂ` via Hermitian
positive definiteness (`Matrix.PosDef`), and global total-power-budget optimality in
**Proposition 1** uses weighted logarithmic water-filling from
`PaperLib.Optimization.Waterfilling`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II-A: VR-Coupled Near-Field Channel (Eqs. (1)–(3)) | `Papers/arxiv-2607.11781/ChannelModel.lean` | `IsBinaryIndicator`, `visibilityRegion`, `subarrayAntennas`, `embedSubarray`, `extractSubarray`, `nearFieldSteeringVec`, `norm_nearFieldSteeringVec_apply`, `norm_sq_nearFieldSteeringVec`, `ricianSubarrayChannel`, `aggregateChannel`, `aggregateChannel_eq_sum_subarrays`, `aggregateChannel_eq_sum_visibilityRegion` |
| Section II-B: Triple-Role VR Coupling (Eqs. (4)–(6)) | `Papers/arxiv-2607.11781/ChannelModel.lean` | `containerNLoS`, `agvScatteringNLoS`, `tripleRoleNLoS`, `tripleRoleNLoS_eq_containerNLoS_of_no_agv_paths`, `coupledVRIndicator`, `coupledVisibilityRegion`, `isBinaryIndicator_coupledVRIndicator`, `coupledVRIndicator_eq_one_iff`, `coupledVRIndicator_eq_zero_iff`, `coupledVRIndicator_le_container`, `coupledVisibilityRegion_subset_container` |
| Section II-C: Received Signal, SINR, and Rate (Eqs. (7)–(8)) | `Papers/arxiv-2607.11781/SignalModel.lean` | `receivedSignal`, `receivedSignal_eq_sum_all`, `desiredSignalPower`, `multiUserInterferencePower`, `sinr`, `achievableRate`, `totalTransmitPower`, `SatisfiesPowerBudget`, `interferenceFreeSNR`, `interferenceFreeRate`, `sinr_le_interferenceFreeSNR`, `achievableRate_le_interferenceFreeRate` |
| Section III, III-A, and III-B: Two-Timescale Problem, Slow Stage, WMMSE Receiver/Weights & PF Refresh (Eqs. (9)–(11), (13)) | `Papers/arxiv-2607.11781/Beamforming.lean` | `pfWeight`, `pfWeightedSumRate`, `pfInterferenceFreeSumRate`, `IsFeasibleAssociation`, `isFeasibleAssociation_container_of_coupled`, `IsAssociationSupported`, `slowStageUtility`, `slowStageObjective`, `slowStageUtility_le_of_contention_le`, `effectiveActiveSet`, `activeAntennaSupport`, `card_activeAntennaSupport`, `maskVec`, `IsMaskedBeamformer`, `isMaskedBeamformer_iff_isAssociationSupported_of_feasible`, `wmmseReceiver`, `wmmseError`, `wmmseWeight`, `wmmseError_eq_inv_one_add_sinr`, `receiverMSE_sub_wmmseError`, `wmmseError_le_receiverMSE`, `wmmseAuxObjective_eq_pfWeightedSumRate`, `wmmseAuxObjective_min_le`, `pfMeanRateUpdate`, `pfWeightUpdate`, `pfWeightUpdate_gt_of_zero_rate` |
| Section III-B: Matrix-Inverted Masked WMMSE Update & Active-Sub-Block KKT Optimality (Eq. (12)) | `Papers/arxiv-2607.11781/MaskedWMMSE.lean` | `wmmseCovarianceOp`, `wmmseCovarianceMatrix`, `wmmseCovarianceMatrix_mulVec`, `posDef_wmmseCovarianceMatrix`, `isUnit_wmmseCovarianceMatrix`, `unmaskedWMMSEUpdate`, `maskedWMMSEUpdate`, `maskVec_maskedWMMSEUpdate`, `wmmseCovarianceOp_unmaskedWMMSEUpdate`, `activeCovarianceMatrix`, `posDef_activeCovarianceMatrix`, `activeMaskedWMMSEUpdate`, `maskVec_wmmseCovarianceOp_activeMaskedWMMSEUpdate`, `wmmseLagrangian`, `wmmseLagrangian_sub_activeMaskedWMMSEUpdate`, `activeMaskedWMMSEUpdate_minimizes_wmmseLagrangian` |
| Section III-C: Disjoint-VR Structure (**Proposition 1**) & WMMSE-to-MRT Reduction | `Papers/arxiv-2607.11781/DisjointVR.lean` | `PairwiseDisjointActiveSets`, `MutuallyInvisibleActiveSets`, `maskVec_aggregateChannel_eq_zero_of_mutuallyInvisible`, `prop_disjoint_interference_vanishes`, `prop_disjoint_decouples`, `maskedMRTBeamformer`, `prop_disjoint_attains_per_user_bound`, `prop_disjoint_attains_interference_free_bound`, `prop_disjoint`, `maskedWMMSEUpdate_proportional_to_maskVec_of_mutuallyInvisible`, `activeMaskedWMMSEUpdate_eq_mrt_of_mutuallyInvisible` |
| Section III-D: Complexity Analysis (Eq. (14)) & Non-Vacuity | `Papers/arxiv-2607.11781/Complexity.lean` | `activeAntennaCount`, `activeAntennaCount_le`, `maxActiveAntennas`, `fastStageComplexity`, `fastStageComplexity_le`, `fastStageComplexity_le_cubic`, `perUserCubicReduction_eq`, `perUserCubicReduction_le`, `nonvacuity_intended_domain_xlmimo` |
