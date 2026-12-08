# Reconstruction and Symmetry of Two-Token Graphs (`arXiv:2610.14135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`, `Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`), covering every definition, construction, lemma, proposition, corollary, theorem, and sharpness example in the paper.

## Source & Attribution

- **Title**: *Reconstruction and Symmetry of Two-Token Graphs*
- **Author(s)**: Yuanming Luo, Hao Hu
- **Copyright**: Copyright © 2026 Yuanming Luo, Hao Hu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14135 (`arXiv:2610.14135v1`, pinned version `arXiv:2610.14135v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Reusable `PaperLib` Modules

General, paper-independent results developed for this formalization reside in:

- `Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic`: `k`-token graphs `SimpleGraph.kTokenGraph` (bridged to `SimpleGraph.tokenGraph` via `SimpleGraph.kTokenGraph_eq_tokenGraph`), two-token graphs `SimpleGraph.twoTokenGraph`, `tokenPair`, induced pair maps `Iso.twoToken` / `twoTokenAutHom`, marked edge sets `tokenEdgeSet` / `tokenEdgeStar`, canonical twin relation `SimpleGraph.IsTwin` (`isTwin_iff_neighborSet_sdiff_eq`), complementation symmetry at middle rank (`tokenGraphComplIsoNatCard`), degree and codegree formulas (`\eqref{eq:degrees}`, `\eqref{eq:disjoint}`), distance and connectivity, four-cycle codegree-two dichotomy, and pair-map faithfulness (`\eqref{eq:pair-map-faithfulness}`).
- `PaperLib.Combinatorics.SimpleGraph.WhitneyLineGraph.StrongIso`: Whitney-type line-graph isomorphism reconstruction (`Iso.ofLineGraphIso`) transferring graph isomorphisms preserving edge stars (`SimpleGraph.starEdges`) to root-graph isomorphisms.
- `PaperLib.Combinatorics.SimpleGraph.AffineProduct`: affine Cartesian-product criterion (`exists_iso_boxProd_of_affineParallelogram`) and `cycleGraphFourIsoBoxProdTopFinTwo` (`C_4 ≃g K_2 □ K_2`).
- `PaperLib.Combinatorics.SimpleGraph.BoxPrimeFactorization`: finite Cartesian-product prime factorization (`exists_piBoxProd_isCartesianPrime`) and coordinate factorization / slice reconstruction APIs (`piBoxProd`, `boxProdCoordPermHom`, `exists_subset_iso_of_boxProd_iso_piBoxProd`).

## Module Structure

All paper-specific declarations live in `namespace Papers.arxiv_2610_14135` and are re-exported by `Papers/arxiv_2610_14135.lean`:

- `Papers/arxiv_2610_14135/EdgePreservation.lean`: Section 3 — Theorem `\label{thm:edge-state-preservation}` (`image_tokenEdgeSet_eq`, `mem_tokenEdgeSet_iff`) plus order-4 (`pathGraphFourComplAut`, `tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne`, `exists_aut_twoTokenGraph_pathGraph_four_not_preserving_edges`) and disconnected order-5 (`exists_aut_twoTokenGraph_k3_sum_bot_two_not_preserving_edges`) sharpness counterexamples.
- `Papers/arxiv_2610_14135/TwinSwitch.lean`: Section 4 — Definition `\label{def:component-switch}` (`IsTwinTwoCut`, `twinTwoCuts`, `componentSwitch`), Corollary `\label{cor:component-switches}` (`\eqref{eq:outside-star-invariance}`, `\eqref{eq:switch-conjugation}`), and Lemma `\label{lem:cut-compatibility}` (`disjoint_of_isTwinTwoCut_ne`, `same_component_of_ne_of_five_le_card`, `componentSwitch_commute`).
- `Papers/arxiv_2610_14135/DifferenceOperator.lean`: Section 5.1 — Lemma `\label{lem:difference-vectors}` (`\eqref{eq:root-difference}`, `twin_iff_diffSubspace_invariant`, `tokenShiftOp_pow_diffVec_dotProduct`).
- `Papers/arxiv_2610_14135/CorrectedMoment.lean`: Section 5.2 — Lemma `\label{lem:corrected-moment}` (`\eqref{eq:corrected-moment}`, `corrected_moment_eq`, `two_mul_sum_diffAdj_sq_le_corrected_moment`, `corrected_moment_nonneg`, `isTwins_of_corrected_moment_eq_zero`).
- `Papers/arxiv_2610_14135/IncidenceDiamond.lean`: Section 5.3 — Pairwise-intersecting non-star diamond lemma (`incidence_diamond`).
- `Papers/arxiv_2610_14135/Normalization.lean`: Section 5.3 — Theorem `\label{thm:marked-map-normalization}` (`marked_map_normalization`, `marked_map_normalization_of_connected`, `marked_map_normalization_switchHom`).
- `Papers/arxiv_2610_14135/ReconstructionSmall.lean`: Section 6 — Lemma `\label{lem:small-unique}` (`nonempty_iso_of_twoTokenGraph_iso_card_three`, `nonempty_iso_of_twoTokenGraph_iso_card_four`) and Lemma `\label{lem:prime}` (`twoTokenGraph_isCartesianPrime`).
- `Papers/arxiv_2610_14135/TokenComponents.lean`: Section 6 — Sector occupancy decomposition (`tokenOccupancy`, `tokenComponentEquivSector`, `connectedComponent_twoTokenGraph_dichotomy`, `natCard_connectedComponent_twoTokenGraph`).
- `Papers/arxiv_2610_14135/Reconstruction.lean`: Section 1 & Section 6 — Connected reconstruction corollary (`nonempty_iso_of_twoTokenGraph_iso_of_connected`), component-type multiplicities (`componentMult_twoTokenGraph_twoTokenGraph`, `componentMult_eq_of_twoTokenGraph_iso`, `componentMult_top_fin_one_eq_of_twoTokenGraph_iso`, `componentMult_top_fin_two_eq_of_twoTokenGraph_iso`), and Theorem `\label{thm:all}` (`twoTokenGraph_reconstruction`, `nonempty_twoTokenGraph_iso_iff`).
- `Papers/arxiv_2610_14135/PointwiseStabilizer.lean`: Section 7 — `edgeStateKernel` (`\mathcal K_E(G)`), `setwiseEdgeStabilizer`, `distVector`, Lemma `\label{lem:edge-state-data}` (`\eqref{eq:edge-state-distance-sum}`, `\eqref{eq:edge-state-square-profile}`), Lemma `\label{lem:edge-state-extension}` (`eq_of_eq_on_dist_le_two`), and Lemma `\label{lem:edge-state-local-partition}` (`localClassRel`, `localClassRel_at_most_two_classes`, `exists_unique_localClassPartition`, `exists_unique_square_of_not_localClassRel`).
- `Papers/arxiv_2610_14135/CoordinateExchange.lean`: Section 8 — Definition `\label{def:coordinate-exchange}` (`boxProdCoordExchange`, `coordExchange`, `piBoxProdCoordExchange`, `primeCoordExchange`), Lemma `\label{lem:exchange-sound}` (`coordExchange_mem_edgeStateKernel`, `coordExchange_mul_conj`), and Lemma `\label{lem:product-twins}` (`cycleGraph_four_of_boxProd_isTwins`, `not_isTwins_of_boxProd_of_five_le_card`, `twinTwoCuts_eq_empty_of_not_isCartesianPrime`).
- `Papers/arxiv_2610_14135/KernelClassification.lean`: Section 8 — Theorem `\label{thm:edge-state-kernel}` (`edgeStateKernel_eq_bot_iff_isCartesianPrime`, `edgeStateKernelMulEquiv`, `natCard_edgeStateKernel`) and `\eqref{eq:prime-exchange-action}` (`primePermHom`, `primeCoordExchangeHom_mul_conj`, `edgeStateKernelActionHom`, `edgeStateKernelMulEquiv_conj`).
- `Papers/arxiv_2610_14135/SwitchModule.lean`: Section 9 — Twin transposition subgroup `\mathcal T_G` (`twinTranspositionSubgroup`, `twinTranspositionSubgroup_normal`, `natCard_twinTranspositionSubgroup`) and Proposition `\label{prop:switch-module}` (`switchHom`, `switchHom_injective`, `switchSubgroup`, `switchSubgroup_inf_induced`, `switchSubgroup_normal_in_induced`, `switchQuotientMulEquiv`, `finrank_switchQuotient`, `finrank_switchQuotient_eq_sub`).
- `Papers/arxiv_2610_14135/OrderedCuts.lean`: Section 9 — Corollary `\label{cor:ordered-cuts}` (`CutOrdering`, `orderedCutAutSubgroup`, `isComplement'_twinTransposition_orderedCutAut`, `aut_mulEquiv_semidirect_orderedCut`, `orderedCutAut_mulEquiv_quotient`, `switch_sup_orderedCut_mulEquiv_semidirect`, `switchSubgroup_sup_orderedCut_eq_sup_induced`).
- `Papers/arxiv_2610_14135/AutomorphismGroups.lean`: Section 1 & Section 10 — Paper-namespace recalls, `\eqref{eq:automorphism-factorization}` (`twoTokenGraph_aut_factorization`), `\eqref{eq:kernel-induced-intersection}` (`edgeStateKernel_inf_induced`), Theorem `\label{thm:groups}` (`aut_twoTokenGraph_cut_decomposition`, `aut_twoTokenGraph_cut_mulEquiv`, `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty`, `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty_sum`, `aut_twoTokenGraph_product_decomposition`, `aut_twoTokenGraph_product_mulEquiv`, `natCard_aut_twoTokenGraph_of_piBoxProd`, `aut_twoTokenGraph_rigid_decomposition`, `aut_twoTokenGraph_rigid_mulEquiv`, `natCard_aut_twoTokenGraph_of_rigid`, `aut_twoTokenGraph_classification`), Theorem `\label{thm:exhaustion}` (`twoTokenGraph_iso_normal_form`, `twoTokenGraph_iso_normal_form_unique_of_rigid`), and the order-4 `C_4` sharpness counterexamples (`cycleGraph_four_twoTokenGraph_iso_completeBipartite`, `natCard_aut_twoTokenGraph_cycleGraph_four`, `natCard_aut_cycleGraph_four`, `cycleGraph_four_componentSwitch_not_commute`).

## Paper-to-Declaration Mapping

| Paper label / result | Location (`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`) | Lean declaration(s) |
|---|---|---|
| Theorem `\label{thm:all}` (Reconstruction) | L92–95, L923–945 | `Papers.arxiv_2610_14135.twoTokenGraph_reconstruction_thm`, `twoTokenGraph_reconstruction`, `nonempty_twoTokenGraph_iso_iff` |
| `\eqref{eq:pair-map-faithfulness}` | L102–104 | `Papers.arxiv_2610_14135.pairMap_faithfulness`, `Papers.arxiv_2610_14135.Prerequisites.Combinatorics.SimpleGraph.TokenGraph.Basic`: `SimpleGraph.coe_twoToken_inter_eq_singleton` |
| Theorem `\label{thm:exhaustion}` (Isomorphism normal form) | L116–128, L1520–1541 | `Papers.arxiv_2610_14135.twoTokenGraph_iso_normal_form`, `twoTokenGraph_iso_normal_form_unique_of_rigid` |
| Theorem `\label{thm:groups}` (Automorphism groups) | L139–159, L1446–1518 | `Papers.arxiv_2610_14135.aut_twoTokenGraph_classification`, `aut_twoTokenGraph_cut_mulEquiv`, `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty`, `natCard_aut_twoTokenGraph_of_twinTwoCuts_nonempty_sum`, `aut_twoTokenGraph_product_mulEquiv`, `natCard_aut_twoTokenGraph_of_piBoxProd`, `aut_twoTokenGraph_rigid_mulEquiv`, `natCard_aut_twoTokenGraph_of_rigid` |
| Lemma `\eqref{eq:degrees}`, `\eqref{eq:disjoint}` (Token identities) | L192–200 | `Papers.arxiv_2610_14135.tokenGraph_degree_eq`, `tokenGraph_codeg_shared_eq`, `tokenGraph_codeg_disjoint_eq` |
| Lemma `\label{lem:connectivity}` | L212–239 | `Papers.arxiv_2610_14135.tokenGraph_edist_tokenEdgeStar_eq`, `tokenGraph_dist_tokenEdgeStar_eq`, `tokenGraph_connected_iff` |
| Lemma `\label{lem:token-square-types}` | L247–265 | `Papers.arxiv_2610_14135.tokenGraph_fourCycle_dichotomy` |
| Theorem `\label{thm:edge-state-preservation}` | L266–398 | `Papers.arxiv_2610_14135.image_tokenEdgeSet_eq`, `image_tokenEdgeSet_eq_of_card_eq`, `mem_tokenEdgeSet_iff` |
| Definition `\label{def:component-switch}` | L409–412 | `Papers.arxiv_2610_14135.IsTwinTwoCut`, `twinTwoCuts`, `componentSwitch` |
| Corollary `\label{cor:component-switches}`, `\eqref{eq:outside-star-invariance}`, `\eqref{eq:switch-conjugation}` | L420–441 | `Papers.arxiv_2610_14135.componentSwitch_sq_eq_one`, `componentSwitch_image_tokenEdgeSet`, `componentSwitch_image_tokenEdgeStar`, `componentSwitch_mul_conj` |
| Lemma `\label{lem:cut-compatibility}` | L443–459 | `Papers.arxiv_2610_14135.disjoint_of_isTwinTwoCut_ne`, `same_component_of_ne_of_five_le_card`, `componentSwitch_commute` |
| Lemma `\label{lem:difference-vectors}`, `\eqref{eq:root-difference}` | L491–527 | `Papers.arxiv_2610_14135.twin_iff_diffSubspace_invariant`, `tokenShiftOp_pow_diffVec_dotProduct` |
| Lemma `\label{lem:corrected-moment}`, `\eqref{eq:corrected-moment}` | L530–592 | `Papers.arxiv_2610_14135.corrected_moment_eq`, `two_mul_sum_diffAdj_sq_le_corrected_moment`, `corrected_moment_nonneg`, `isTwins_of_corrected_moment_eq_zero` |
| Pairwise-intersecting / incidence diamond lemma | L595–683 | `Papers.arxiv_2610_14135.incidence_diamond` |
| Theorem `\label{thm:marked-map-normalization}` | L685–808 | `Papers.arxiv_2610_14135.marked_map_normalization`, `marked_map_normalization_switchHom`, `marked_map_normalization_of_connected` |
| Lemma `\label{lem:small-unique}` | L810–818 | `Papers.arxiv_2610_14135.nonempty_iso_of_twoTokenGraph_iso_card_three`, `nonempty_iso_of_twoTokenGraph_iso_card_four` |
| Connected reconstruction corollary | L820–829 | `Papers.arxiv_2610_14135.nonempty_iso_of_twoTokenGraph_iso_of_connected` |
| Lemma `\label{lem:prime}` | L831–866 | `Papers.arxiv_2610_14135.twoTokenGraph_isCartesianPrime` |
| Sector occupancy & multiplicity decomposition | L868–922 | `Papers.arxiv_2610_14135.connectedComponent_twoTokenGraph_dichotomy`, `natCard_connectedComponent_twoTokenGraph`, `componentMult_twoTokenGraph_twoTokenGraph`, `componentMult_eq_of_twoTokenGraph_iso` |
| Lemma `\label{lem:edge-state-data}`, `\eqref{eq:edge-state-distance-sum}`, `\eqref{eq:edge-state-square-profile}` | L958–990 | `Papers.arxiv_2610_14135.edgeStateKernel_dist_add_eq`, `edgeStateKernel_dist_eq_two` |
| Lemma `\label{lem:edge-state-extension}` | L992–1009 | `Papers.arxiv_2610_14135.eq_of_eq_on_dist_le_two` |
| Lemma `\label{lem:edge-state-local-partition}` | L1011–1083 | `Papers.arxiv_2610_14135.localClassRel_equivalence`, `localClassRel_at_most_two_classes`, `exists_unique_localClassPartition`, `exists_unique_square_of_not_localClassRel` |
| Definition `\label{def:coordinate-exchange}` | L1086–1089 | `Papers.arxiv_2610_14135.boxProdCoordExchange`, `coordExchange`, `piBoxProdCoordExchange`, `primeCoordExchange` |
| Lemma `\label{lem:exchange-sound}` | L1092–1105 | `Papers.arxiv_2610_14135.coordExchange_mem_edgeStateKernel`, `coordExchange_mul_conj` |
| Lemma `\label{lem:product-twins}` | L1107–1124 | `Papers.arxiv_2610_14135.cycleGraph_four_of_boxProd_isTwins`, `not_isTwins_of_boxProd_of_five_le_card`, `twinTwoCuts_eq_empty_of_not_isCartesianPrime` |
| Lemma `\label{lem:distance-product}` (Affine Cartesian-product criterion) | L1126–1239 | `Papers.arxiv_2610_14135.iso_boxProd_of_affineParallelogram`, `PaperLib.Combinatorics.SimpleGraph.AffineProduct`: `exists_iso_boxProd_of_affineParallelogram` |
| Theorem `\label{thm:edge-state-kernel}`, `\eqref{eq:prime-exchange-action}` | L1241–1314 | `Papers.arxiv_2610_14135.edgeStateKernel_eq_bot_iff_isCartesianPrime`, `edgeStateKernelMulEquiv`, `natCard_edgeStateKernel`, `edgeStateKernelActionHom`, `edgeStateKernelMulEquiv_conj` |
| Proposition `\label{prop:switch-module}` | L1330–1401 | `Papers.arxiv_2610_14135.twinTranspositionSubgroup_normal`, `natCard_twinTranspositionSubgroup`, `switchHom_injective`, `switchSubgroup_inf_induced`, `switchSubgroup_normal_in_induced`, `switchQuotientMulEquiv`, `finrank_switchQuotient`, `finrank_switchQuotient_eq_sub` |
| Corollary `\label{cor:ordered-cuts}` | L1411–1443 | `Papers.arxiv_2610_14135.isComplement'_twinTransposition_orderedCutAut`, `aut_mulEquiv_semidirect_orderedCut`, `orderedCutAut_mulEquiv_quotient`, `switch_sup_orderedCut_mulEquiv_semidirect`, `switchSubgroup_sup_orderedCut_eq_sup_induced` |
| `\eqref{eq:automorphism-factorization}`, `\eqref{eq:kernel-induced-intersection}`, `\eqref{eq:cut-aut-decomposition}`, `\eqref{eq:product-aut-decomposition}`, `\eqref{eq:rigid-aut-decomposition}` | L1446–1518 | `Papers.arxiv_2610_14135.twoTokenGraph_aut_factorization`, `edgeStateKernel_inf_induced`, `aut_twoTokenGraph_cut_decomposition`, `aut_twoTokenGraph_product_decomposition`, `aut_twoTokenGraph_rigid_decomposition` |
| Order-4 & disconnected sharpness examples (`P_4`, `K_3 ⊔ 2K_1`, `C_4`) | L183–185, L273–276, L1543–1556 | `Papers.arxiv_2610_14135.tokenGraphComplIsoNatCard_pathGraph_four_image_tokenEdgeSet_ne`, `exists_aut_twoTokenGraph_k3_sum_bot_two_not_preserving_edges`, `cycleGraph_four_twoTokenGraph_iso_completeBipartite`, `natCard_aut_twoTokenGraph_cycleGraph_four`, `natCard_aut_cycleGraph_four`, `cycleGraph_four_componentSwitch_not_commute` |
