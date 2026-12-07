# The Class Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Ivanov, *"The Class Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two"*, `arXiv:2609.02389v1` (2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheorem` axioms and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *The Class Edge-Reconstruction Number of a Maximal Planar Graph Is One or Two*
- **Author(s)**: Sergey Ivanov
- **Copyright**: Copyright © 2026 Sergey Ivanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.02389 (`arXiv:2609.02389v1`, `maximal_planar_edge_reconstruction_v2.tex`); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable mathematical definition, lemma, proposition, theorem, and corollary in `arXiv:2609.02389v1` is formalized in `namespace Papers.arxiv_2609_02389` on canonical `SimpleGraph` (`SimpleGraph.IsMaximalPlanarGraph`, `SimpleGraph.RotationMap`, `SimpleGraph.PlanarMap`, `SimpleGraph.triangularDipyramidGraph`, `SimpleGraph.octahedronGraph`) and `Multiset` / `Finsupp` carriers, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Excluded non-proof section**: Appendix F (, *"Independent computational audit"*) reports an external `plantri` / `nauty` / `NetworkX` check up to `13` vertices which the author explicitly designates as corroborative only and not used in any proof.
- **Multiset convention**: Directly encoded by defining `edgeDeck G : Multiset UnlabeledGraph` and subdeck selection via multiset containment `S ≤ edgeDeck G`.

## Module & Statement Correspondence

| Module | Contents & Source Labels (`arXiv:2609.02389v1`) |
|:--- |:--- |
| `Papers/arxiv_2609_02389/Basic.lean` | `UnlabeledGraph`, `unlabeledClass`, `edgeDeck`, `IdentifiesWithinM`, `cernM`, `IsMaximalPlanarParent`; One-card test  (`one_card_test`); Small orders $n \in \{3,4,5\}$  (`small_orders_unique_and_cernM_one`, `cernM_eq_one_of_card_le_five`); Five-vertex triangulation $K_5 - e$  (`cernM_triangularDipyramidGraph`). |
| `Papers/arxiv_2609_02389/DegreeBookkeeping.lean` | Decidability-free vertex degree `vdeg`, degree-count vector `degCountVec`, endpoint-degree vector `endpointDegVec`, injective degree-shift operator `shiftOp`; Deletion identity  (`degCountVec_deleteEdges_singleton`, `shiftOp_injective`); Residual identity & mass trichotomy  /  (`residual_eq_of_iso`, `residual_posPart_negPart_mass`, `residual_dichotomy`, `residual_dichotomy_degree`). |
| `Papers/arxiv_2609_02389/Triangulation.lean` | Combinatorial $2$- and $3$-vertex-connectivity (`isVertexConnected_three_of_isMaximalPlanarGraph`), Euler degree bounds $3 \le \delta(G) \le 5$ (`three_le_ncard_neighborSet_of_isMaximalPlanarGraph`, `exists_ncard_neighborSet_le_five_of_isMaximalPlanarGraph`), and existence of spherical rotation maps (`exists_spherical_rotationMap_of_isMaximalPlanarGraph`) for . |
| `Papers/arxiv_2609_02389/TriangulationFaces.lean` | Triangular face period `3` (`minimalPeriod_facePerm_eq_three`), facial opposite vertex `faceOpp`, cyclic vertex link (`linkDart`, `linkVert`), and $K_5$-minor noncrossing of degree-$4$ and degree-$5$ link blocker chords (`not_both_crossing_chords_link_four`, `not_both_crossing_chords_link_five`; ). |
| `Papers/arxiv_2609_02389/FlipSurgery.lean` | Flippable darts `IsFlippableDart`, diagonal flip `flipGraph`, complete length-$4$/length-$3$ face-cycle structure of `deleteEdgeMap` (`minimalPeriod_deleteEdgeMap_facePerm_quad`, `minimalPeriod_deleteEdgeMap_facePerm_not_mem`), and maximal planarity of `flipGraph` (`isMaximalPlanarGraph_flipGraph`; ). |
| `Papers/arxiv_2609_02389/TwoParent.lean` | Two-parent lemma  /  (`isVertexConnected_three_deleteEdges_of_isFlippableDart`, `exists_iso_or_iso_flipGraph_of_isMaximalPlanarParent`, `two_parent_lemma`), flip degree-shift formulas (`vdeg_flipGraph_*`), and two-card multiplicity reduction (`identifiesWithinM_pair_of_count_lt`). |
| `Papers/arxiv_2609_02389/HighDegree.lean` | Incident flippable-spoke bounds  (`incident_flips`, `incident_flips_degree`), low--low flippable edge  (`exists_flippable_dart_low_low`), and the $\delta(G) \ge 4$ proposition  /  (`exists_subdeck_card_le_two_of_four_le_vdeg`, `cernM_le_two_of_four_le_vdeg`, `cernM_le_two_of_four_le_degree`). |
| `Papers/arxiv_2609_02389/CubicCase.lean` | Adjacent cubic vertices force $K_4$  (`iso_completeGraph_fin_four_of_adj_cubic`), cubic independence and vertex-deletion maximal planarity  (`not_adj_of_vdeg_eq_three`, `isMaximalPlanarGraph_induce_compl_of_vdeg_eq_three`, `exists_spherical_rotationMap_face_induce_compl_of_vdeg_eq_three`, `cubic_independent_and_deleteVertex`), and the cubic-vertex proposition  /  (`exists_subdeck_card_le_two_of_exists_vdeg_eq_three`, `cernM_le_two_of_exists_vdeg_eq_three`, `cernM_le_two_of_exists_cubic`). |
| `Papers/arxiv_2609_02389/Sharpness.lean` | Bipyramid $B_m$ (`bipyramidGraph`) and face-inserted bipyramid $J_m$ (`insertedBipyramidGraph`), infinite one-card family  (`isMaximalPlanarGraph_insertedBipyramidGraph`, `cernM_insertedBipyramidGraph`), and octahedral sharpness  (`isMaximalPlanarGraph_octahedronGraph`, `cernM_octahedronGraph`). |
| `Papers/arxiv_2609_02389/Main.lean` | Main theorem  (`exists_subdeck_card_le_two_identifiesWithinM`, `main_theorem`) and exact value-set corollary  (`cernM_eq_one_or_eq_two`, `cernM_mem_pair`, `cernM_values_and_maximum`). |
| `Papers/arxiv_2609_02389.lean` | Root umbrella module re-exporting all modules in `Papers.arxiv_2609_02389`. |
