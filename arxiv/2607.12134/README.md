# The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling and Its Breakdown

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Guillaume Lecomte's paper *The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling and Its Breakdown* (`arXiv:2607.12134`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Guillaume Lecomte, *The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling and Its Breakdown*, `arXiv:2607.12134v1` (`ceiling_arxiv.tex`).

None.

## Source & Attribution

- **Title**: *The Certification Limits of KS-Type Layer Relaxations: A Square-Root Ceiling and Its Breakdown*
- **Author(s)**: Guillaume Lecomte
- **Copyright**: Copyright © 2026 Guillaume Lecomte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12134 (`arXiv:2607.12134`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in `ceiling_arxiv.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The paper's concluding open problem (Question 1, , asking to determine $\mathcal{F}_{\mathrm{LJ}} \cap [-q, -8319/12288]$ and whether $\mathcal{F}_{\mathrm{LJ}}$ is a single interval $(-C, \gamma_c)$) is an explicitly open research question in the source paper; the proved inclusions $(-C, -q) \subseteq \mathcal{F}_{\mathrm{LJ}}$ and $\mathcal{F}_{\mathrm{LJ}} \cap ((-\infty, -C] \cup (-8319/12288, \infty)) = \emptyset$ delimiting the reentrant regimes are formalized in full.

## Module Structure

All declarations live in `namespace Papers.arxiv_2607_12134` and are re-exported by [`Papers/arxiv_2607_12134.lean`](Papers/arxiv_2607_12134/):

- [`Papers/arxiv_2607_12134/Defs.lean`](Papers/arxiv_2607_12134/Defs.lean) — Abstract layer systems (`LayerSpace`, `configSize`), separable bilinear layer relaxations (`BilinearLayerRelaxation`), admissible compositions (`layerCompositions`), span exclusion and relaxation span $\rho(N)$, per-unit-size reference sequences (`refFromSeq`, `refSup`, `IsSoundRefOn`), witness axioms `(W1)` and `(W2)` (`HasPairWitness`, `HasChainArmWitness`), kernel coupling sums ($B_m$, $\Phi_m(c)$, $\overline{\Phi}_m$), and ceiling rate constants ($\kappa_0$, $w$, $v$).
- [`Papers/arxiv_2607_12134/AbstractCeiling.lean`](Papers/arxiv_2607_12134/AbstractCeiling.lean) — Linear intra-layer ceiling (`layerCost_le_armPotential`, `layerCost_le_upperArmPotential`), nearest-neighbour weight bound (`nearestBound_le_kernel_one`), full-span exclusion dichotomy (`allOnesCoupling_lt_of_isExcludedSpan`, `sum_kernel_half_lt_two_mul_ceilingBudget`), linear ceiling under exclusion (`layerCost_le_eight_mul_ceilingBudget`), two-pile crossing engine (`deficit_le_explicit_of_kernel_ge`), universal square-root ceiling (`deficit_le_explicit_of_ge`, `exists_deficit_le_two_mul_sqrt_add`, `deficit_isBigO_sqrt`, `deficit_isLittleO_rpow_one_sub`), normalized specialization ($\gamma = 0$), rate-constant monotonicity (`antitoneOn_ceilingRate_of_half_le`, `ceilingRate_le_max_refSup_half`), and abstract threshold sharpness at $\gamma = -1/2$ (`ThresholdCluster`, `thresholdRelaxation`, `exists_sharp_threshold_linear_deficit`).
- [`Papers/arxiv_2607_12134/GeometricCluster.lean`](Papers/arxiv_2607_12134/GeometricCluster.lean) — Oriented 3D unit-slab cluster configurations (`unitLayer`, `xExtent`, `ClusterConfig`, `LennardJonesCluster`), span-diameter relation $D - 2 < \mathrm{diam}(X) < D$, verification of `(W1)` and `(W2)` for Lennard--Jones, general attractive-tail pair potentials, Morse ($a > 0$), and Mie ($0 < q < p$), the three-atom Lennard--Jones chain witness $X_3$ (`threeAtomChain`, `two_mul_kernel_one_add_kernel_two_ge`), and the conservative Lennard--Jones relaxation (`conservativeLJRelaxation`).
- [`Papers/arxiv_2607_12134/GeometricEndpoint.lean`](Papers/arxiv_2607_12134/GeometricEndpoint.lean) — Geometric square-root ceilings and certified diameter bound (`lennardJones_diam_lt_relaxationSpan`), persistence of the $O(\sqrt{N})$ ceiling on $(-8319/12288, -1/2]$ and at $\gamma = -1/2$ (`lennardJones_deficit_le_explicit_geoEndpoint`, `lennardJones_deficit_le_explicit_at_neg_half`, `lennardJones_deficit_isBigO_sqrt_of_gt_endpoint`), zeta constants $q = 1 + 2\zeta(6) - \zeta(12)$ and $K = 1 + 2q$, and the elongated Lennard--Jones cluster energy bound (`neg_energy_lennardJonesCluster_le_of_stability`).
- [`Papers/arxiv_2607_12134/GeometricFailure.lean`](Papers/arxiv_2607_12134/GeometricFailure.lean) — Energy-scale rescaling (`RescaledLayerSpace`, `BilinearLayerRelaxation.deficit_le_explicit_of_rescaled`), exact 3D Lennard--Jones ground-state reference and bulk stability constant $C$ (`ljGroundEnergy`, `ljBulkConst`, `ljGroundRefSeq`, `refSup_ljGroundRefSeq`, `refSup_le_ljBulkConst_of_isSoundLJRef`), geometric linear-deficit failure on $(-C, -q)$ (`geoFailureRelaxation`, `eventually_linear_deficit_geoFailureRelaxation`, `exists_geoFailure_for_singletonCost`), vanishing deficit for $\gamma \le -C$ (`relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst`), and reentrant regime localization for $\mathcal{F}_{\mathrm{LJ}}$ (`ljLinearDeficitSet`, `Ioo_neg_ljBulkConst_neg_ljZetaConst_subset_ljLinearDeficitSet`, `disjoint_ljLinearDeficitSet_union`).

Supporting statistical-mechanics prerequisites on pairwise cluster energies, Fisher--Ruelle stability, and Fekete ground-state thermodynamic limits are formalized in `PaperLib/Analysis/PotentialTheory/PairPotential/Basic.lean` and `PaperLib/Analysis/PotentialTheory/PairPotential/Stability.lean`.

## Source Correspondence

| Source Item (`ceiling_arxiv.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1 | `LayerSpace`, `configSize`, `span_le_configSize`, `one_le_configSize` |
| Definition 2 | `BilinearLayerRelaxation`, `singletonCost`, `IsNormalized`, `relaxationEnergy`, `IsLowerBoundOn`, `layerCompositions`, `minRelaxationEnergy`, `IsExcludedSpan`, `relaxationSpan`, `refFromSeq`, `refSup`, `IsSoundRefOn` |
| Definition 3 | `chainArmPop`, `HasPairWitness`, `HasChainArmWitness` |
| Remark 1 | `RescaledLayerSpace`, `BilinearLayerRelaxation.rescale`, `BilinearLayerRelaxation.deficit_le_explicit_of_rescaled` |
| Theorem 1 | `BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_add`, `BilinearLayerRelaxation.deficit_isBigO_sqrt`, `BilinearLayerRelaxation.deficit_isLittleO_rpow_one_sub`, `BilinearLayerRelaxation.not_exists_frequently_rpow_one_sub_le_deficit` |
| Corollary 1 | `BilinearLayerRelaxation.exists_deficit_le_two_mul_sqrt_refSup_add` |
| Proposition 1 | `BilinearLayerRelaxation.deficit_le_explicit_of_ge`, `BilinearLayerRelaxation.deficit_le_explicit_of_lt`, `BilinearLayerRelaxation.deficit_le_two_mul_sqrt_add_const` |
| Remark 2 | `antitoneOn_ceilingRate_of_half_le`, `BilinearLayerRelaxation.ceilingRate_le_max_refSup_half` |
| Lemma 1 | `BilinearLayerRelaxation.layerCost_le_armPotential`, `BilinearLayerRelaxation.layerCost_le_upperArmPotential` |
| Lemma 2 | `BilinearLayerRelaxation.nearestBound_le_kernel_one`, `BilinearLayerRelaxation.kernel_one_pos_of_gt_neg_half`, `BilinearLayerRelaxation.one_le_kernel_one_of_isNormalized` |
| Exclusion dichotomy | `BilinearLayerRelaxation.allOnesCoupling_lt_of_isExcludedSpan`, `BilinearLayerRelaxation.pos_add_singletonCost_of_isExcludedSpan`, `BilinearLayerRelaxation.sum_kernel_half_lt_of_isExcludedSpan`, `BilinearLayerRelaxation.sum_kernel_half_lt_two_mul_ceilingBudget` |
| Lemma 3 | `BilinearLayerRelaxation.layerCost_le_eight_mul_ceilingBudget` |
| Proposition 2 | `ClusterConfig`, `LennardJonesCluster`, `ClusterConfig.span_sub_two_lt_diam_and_diam_lt_span`, `instHasPairWitnessLennardJonesCluster`, `instHasChainArmWitnessLennardJonesCluster`, `lennardJones_deficit_isBigO_sqrt`, `lennardJones_diam_lt_relaxationSpan` |
| Remarks 4 & 5 | `refSup_le_ljBulkConst_of_isSoundLJRef`, `conservativeLJRelaxation`, `isLowerBoundOn_conservativeLJRelaxation` |
| Proposition 3 | `hasPairWitness_clusterConfig`, `hasChainArmWitness_clusterConfig`, `hasPairWitness_morse`, `hasChainArmWitness_morse`, `hasPairWitness_mie`, `hasChainArmWitness_mie`, `pairPotential_exists_deficit_le_two_mul_sqrt_add`, `morse_exists_deficit_le_two_mul_sqrt_add`, `mie_exists_deficit_le_two_mul_sqrt_add` |
| Proposition 4 | `ThresholdCluster`, `thresholdRelaxation`, `thresholdRefSeq`, `relaxationSpan_thresholdRelaxation`, `exists_sharp_threshold_linear_deficit` |
| Proposition 5 | `threeAtomChain`, `two_mul_kernel_one_add_kernel_two_ge`, `geoEndpointKernelBound`, `BilinearLayerRelaxation.geoEndpointRate`, `lennardJones_deficit_le_explicit_geoEndpoint`, `lennardJones_deficit_le_explicit_at_neg_half`, `lennardJones_deficit_isBigO_sqrt_of_gt_endpoint` |
| Proposition 6 | `ljZetaConst`, `ljCrossConst`, `neg_energy_lennardJonesCluster_le_of_stability`, `ljGroundEnergy`, `ljBulkConst`, `ljGroundRefSeq`, `refSup_ljGroundRefSeq`, `ljZetaConst_lt_ljBulkConst`, `geoFailureTheta`, `one_div_125_le_geoFailureTheta`, `geoFailureRelaxation`, `isLowerBoundOn_geoFailureRelaxation`, `singletonCost_geoFailureRelaxation_le`, `eventually_linear_deficit_geoFailureRelaxation`, `exists_geoFailure_for_singletonCost` |
| Proposition 7 | `relaxationSpan_eq_self_of_singletonCost_le_neg_ljBulkConst`, `relaxationSpan_eq_self_of_isSoundRefOn_of_singletonCost_le` |
| Reentrant regime summary | `ljLinearDeficitSet`, `Ioo_neg_ljBulkConst_neg_ljZetaConst_subset_ljLinearDeficitSet`, `disjoint_ljLinearDeficitSet_union` |
