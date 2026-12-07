# Low-Subpacketization MIMO Coded Caching with Flexible Stream Allocation (`arXiv:2606.01353v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Low-Subpacketization MIMO Coded Caching with Flexible Stream Allocation*
- **Author(s)**: Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli
- **Copyright**: Copyright © 2026 Mohammad NaseriTehrani, MohammadJavad Salehi, Antti Tölli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01353 (`arXiv:2606.01353v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every compiled mathematical definition, constructive scheme, theorem,
lemma, remark, and analytical numerical table in `arXiv:2606.01353v2`, proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **System Model (Section II)**: MIMO broadcast channel received vector `mimoReceivedSignal`,
  linear receive combiner `receiveCombine`, per-transmission duration `transmissionTime`, total
  delivery time `totalDeliveryTime`, symmetric rate `symmetricRate`, circularly symmetric
  unit-variance complex Gaussian law $\mathcal{CN}(0, 1)$
  (`ProbabilityTheory.stdComplexGaussianMeasure`, `nullSingletonClass_stdComplexGaussianMeasure`,
  `integral_stdComplexGaussianMeasure`), additive receiver noise law (`gaussianNoiseMeasure`,
  `map_receiveCombine_gaussianNoiseMeasure`), i.i.d. channel measure `gaussianMimoChannelMeasure`
  with zero mean and unit second moment, and almost-sure channel genericity
  (`ae_isGenericMimoChannel_gaussian`).
- **Virtual Decomposition and Main Theorem (Section III, Theorem 1)**: Group partition
  (`userGroup`, `userGroupEquiv`), shared-cache placement (`cacheSubfileSets`,
  `groupCachedSubfiles`, `userCachedSubfiles`, exact memory bound `card_userCachedSubfiles_mul`),
  virtual MISO (V-MISO) intra-group zero-forcing (`virtualNullingMatrix`, `virtualZfBeamformer`,
  `virtualMisoTransmit`, `virtualMiso_linear_decodable`), elevated $\beta$-stream MIMO nulling and
  Moore–Penrose right-inverse beamforming (`elevatedNullingMatrix`, `mimoReceiveCombiner`,
  `mimoZfBeamformer`, converse necessity `zf_spatial_dimension_necessary`), constructive
  `proposedMimoCachingScheme`, Theorem 1 (`main_virtual_decomposition`), and Example 1
  (`example1_feasible`, `example1_vandermonde_noiseless_recovery`).
- **Subpacketization Scaling and Non-Integer Extensions (Section III, Remarks 1 & 2)**:
  Finite-regime subpacketization reduction (`subpacketizationRatio_lt_one`), Stirling and
  falling-binomial asymptotic equivalences (`choose_mul_isEquivalent_binaryEntropy`,
  `pred_choose_isEquivalent_pow_div_factorial`), exponential scaling
  `subpacketizationRatio_isEquivalent` and `subpacketizationRatio_isBigO`, phantom-user padding
  (`paddedUsers`, `tendsto_paddedUsers_div`), and adjacent-integer memory sharing
  (`memoryShareWeight`, `memoryShare_convex_combination`).
- **DoF Gap Analysis and Tables I–II (Section III, Lemma 1 & Section IV)**:
  DoF-optimized baseline feasibility (`IsDofOptimizedFeasible`, `dofOptimizedFeasiblePoints`),
  maximum achievable DoFs (`proposedMaxDof`, `dofOptimizedMaxDof`), Lemma 1 worst-case DoF gap
  bound (`dof_gap_le`, `dof_gap_maximizers_le`), coprime characterization
  (`proposedMaxDof_eq_of_coprime`), $L - 1$ tightness witness at `(K, t, L, G) = (80, 3, 13, 6)`
  (`dof_gap_tight_witness`), and full verification of Tables I and II on
  `(K, t, L, G) = (24, 12, 13, 2)` (`dof_comparison_table_points`,
  `dof_comparison_table_baseline_subpacketization`, `dof_comparison_max_dof_gap`).
- **Out of Scope**: Section IV finite-SNR convex/SCA symmetric-rate simulation plots (Figure 2) and
  the constrained-subpacketization user-scaling simulation plot (Figure 3) are empirical numerical
  figures and are not formalized.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2606_01353.lean](Papers/arxiv_2606_01353/) | Root export module re-exporting the formalization. |
| [Defs.lean](Papers/arxiv_2606_01353/Defs.lean) | Section II channel/rate definitions, Section III feasibility predicates, subpacketization, `IsGenericMimoChannel`, and `LinearMimoCachingScheme`. |
| [PlacementAndVirtualMiso.lean](Papers/arxiv_2606_01353/PlacementAndVirtualMiso.lean) | User grouping, shared-cache placement, active group sets, V-MISO ZF transmission, and Example 1 combinatorics. |
| [MimoElevationAndMain.lean](Papers/arxiv_2606_01353/MimoElevationAndMain.lean) | Elevated nulling matrix, spatial necessity, constructive MIMO ZF scheme, Theorem 1 (`main_virtual_decomposition`), and Vandermonde recovery. |
| [SubpacketizationAsymptotics.lean](Papers/arxiv_2606_01353/SubpacketizationAsymptotics.lean) | Remark 1 Stirling subpacketization asymptotics and Remark 2 phantom-user padding and memory sharing. |
| [DofGapAnalysis.lean](Papers/arxiv_2606_01353/DofGapAnalysis.lean) | DoF-optimized baseline comparison, Lemma 1 (worst-case DoF gap bound), tightness witness, and Tables I–II verifications. |
| [GaussianChannelGenericity.lean](Papers/arxiv_2606_01353/GaussianChannelGenericity.lean) | Canonical complex Gaussian $\mathcal{CN}(0, 1)$ channel/noise laws and almost-sure linear decodability. |
