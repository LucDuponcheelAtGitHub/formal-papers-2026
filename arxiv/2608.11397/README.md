# A Probabilistic Interpretation of the Ball Mapper Graph

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John Rick Manzanares and Jay-Anne Bulauan, *A Probabilistic Interpretation of the Ball Mapper Graph*, `arXiv:2608.11397v1` (2026).

## Scope & Verification

Every definition, construction, worked example, proposition, and stability bound in `arXiv:2608.11397v1` is formalized inside `namespace Papers.arxiv_2608_11397` and verified solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems and no open-conjecture or preprint hypotheses.

In Section 3.3 (`main.tex` lines 806–810 and Section 4), the authors state the recomputed-cover fused Gromov–Wasserstein estimate $\mathrm{FGW}_{p, \eta}(\mathsf{G}_X, \mathsf{G}_{X'}) \le C_1 \delta + C_2 b_\delta + C_3 r_\delta$ as a conditional stability principle requiring Lipschitz continuity assumptions on the membership rule, vertex features, and relation functions; `FusedStability.lean` formalizes both an unconditional fixed-cover $\mathrm{FGW}_{1, \eta}$ stability bound and a quantitative recomputed-cover $\mathrm{FGW}_{1, \eta}$ stability theorem under canonical `LipschitzWith` regularity hypotheses on localized radial-basis profiles, vertex feature maps, and pairwise landmark relations.

## Module Map

| Module | Paper Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_11397/CoverAndKernel.lean` | Sections 2.1–2.2 | $\varepsilon$-nets (`IsEpsilonNet`, `exists_isEpsilonNet`), indexed landmark families (`IsLandmarkFamily`), Čech nerve and $1$-skeleton Ball Mapper graphs (`ballMapperNerve`, `ballMapperGraph`, `ballMapperGraphIso`) on `AbstractSimplicialComplex.nerve` and `AbstractSimplicialComplex.oneSkeleton`, subordinate partitions of unity (`IsSubordinate`, `subordinateScoreKernel`), uniform-on-support, prescribed-support, and localized radial-basis rules (`uniformKernel`, `prescribedKernel`, `radialKernel`, `gaussianKernel`, `constOneKernel_eq_uniformKernel`, `invDistKernel`, `priorRadialKernel`), and row-stochastic membership matrices (`membershipMatrix`). |
| `Papers/arxiv_2608_11397/OverlapMatrix.lean` | Sections 2.3–2.4 | Finite Markov kernels bridged to `ProbabilityTheory.Kernel` and `ProbabilityTheory.IsMarkovKernel` (`ballMapperIndexKernel`, `toMeasure_bind_ballMapperIndexKernel`), pushforward vertex distributions (`vertexDistribution`, `sum_vertexWeight_eq_one`), soft overlap matrices $Q = W^\top D_\mu W$ (`softOverlapMatrix_eq_transpose_mul_diagonal_mul`, `softOverlapMatrix_symm`, `softOverlapMatrix_posSemidef`, `sum_softOverlapMatrix_row`, `softOverlapProbMeasure`), comparison with classical overlap counts (`classicalOverlapCount_pos_of_softOverlapMatrix_pos`), and the three-point worked example (`sampleVertexDist_entries`, `sampleSoftOverlap_entries`, `sampleSoftOverlap_zero_one_ne_classical`). |
| `Papers/arxiv_2608_11397/TransportComparison.lean` | Section 3.1 | Probabilistic Ball Mapper graph tuples (`ProbBallMapperGraph`), normalized vertex degree (`normalizedDegree`) and normalized soft-overlap spread (`normalizedOverlapSpread`), weighted $\ell^p$ vertex feature spaces (`VertexFeature`, `IntrinsicVertexFeature`, `WeightedVertexFeature`), pushforward feature measures $\alpha_X = (\phi_X)_* \nu_X$ (`featureMeasure`, `featureMeasure_eq_map`), finite couplings (`FinProbCoupling`, `finProbCouplingEquivTransportMatrix`), and $p$-Wasserstein vertex distances bridged to `TauCeti.wassersteinEDist` (`vertexWassersteinDist`, `exists_min_featureTransportCost`, `wassersteinEDist_featureMeasure_eq`). |
| `Papers/arxiv_2608_11397/RelationalComparison.lean` | Section 3.2 | Relational structural cost bridged to `TauCeti.gromovWassersteinObjective` (`structuralCost_eq_gromovWassersteinObjective`), fused Gromov–Wasserstein discrepancy (`fgwDiscrepancy`, `exists_min_fgwCost`), endpoint identities (`fgwDiscrepancy_zero_eta`, `fgwDiscrepancy_one_eta_eq_gromovWassersteinEDist`), symmetry, self-vanishing, and finite-gluing triangle inequality (`fgwDiscrepancy_triangle`), shortest-path and Cauchy–Schwarz normalized soft-overlap dissimilarities (`shortestPathRel_triangle`, `softOverlap_le_sqrt_vertexWeight_mul`, `softOverlapDissimilarity`), common-cover comparisons, and unequal-cardinality non-vacuity (`sample_fgwDiscrepancy_unequal_card`). |
| `Papers/arxiv_2608_11397/PerturbationStability.lean` | Sections 3.3, 4 | Indexed $\delta$-perturbations (`IsDeltaPerturbation`), $\delta$-boundary bands and boundary mass (`boundaryBand`, `boundaryMass`), active-set invariance outside $B_\delta$ (`activeIndexSet_eq_of_notMem_boundaryBand`), regionwise $\ell^1$-Lipschitz radial-basis assignments (`isRegionwiseLipschitz_radialKernel`, `isRegionwiseLipschitz_uniformKernel`, `isRegionwiseLipschitz_gaussianKernel`, `isRegionwiseLipschitz_invDistKernel`, `truncatedLinearKernel`), fixed-cover $\ell^1$ and Frobenius stability (`sampledVertexWeight_l1_stability`, `rankOneOuter_frobenius_le`, `sampledSoftOverlap_frobenius_stability`), binary adjacency jump witness (`exists_deltaPerturbation_binaryAdj_discontinuity`), and recomputed-cover landmark Hausdorff shift (`landmarkHausdorffShift_eq_max_sup_inf`). |
| `Papers/arxiv_2608_11397/FusedStability.lean` | Sections 3.2–3.3 | Maximal diagonal couplings (`maximalDiagonalCoupling`, `sum_offDiag_maximalDiagonalCoupling`), common-cover $\mathrm{FGW}_{1, \eta}$ bounds (`fgwDiscrepancy_one_le_of_commonCover`), unconditional fixed-cover fused stability (`fixedCover_fgwDiscrepancy_stability`), and recomputed-cover radial-basis $\mathrm{FGW}_{1, \eta}$ stability under `LipschitzWith` regularity (`recomputedRadial_fgwDiscrepancy_stability`, `exists_recomputedRadial_fgw_stability_witness`). |
| `Papers/arxiv_2608_11397.lean` | All sections | Top-level umbrella re-exporting all six leaf modules. |

## Formalization Notes

**Paper**: John Rick Manzanares, Jay-Anne Bulauan, *A Probabilistic Interpretation of the Ball Mapper Graph*, `arXiv:2608.11397v1` (2026).

None.

## Source & Attribution

- **Title**: *A Probabilistic Interpretation of the Ball Mapper Graph*
- **Author(s)**: John Rick Manzanares, Jay-Anne Bulauan
- **Copyright**: Copyright © 2026 John Rick Manzanares, Jay-Anne Bulauan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11397 (`arXiv:2608.11397v1`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
