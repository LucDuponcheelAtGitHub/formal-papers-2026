# Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`).

## Formalization Notes

See `## Formalization Notes` (`None.`).

Source: Qing Xia, *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature* (`arXiv:2609.12125`, `Curvature-Distortion_Numbers_of_Graphs__Nonnegative_Lin--Lu--Yau_Curvature.tex`).

## Source & Attribution

- **Title**: *Curvature-Distortion Numbers of Graphs: Nonnegative Lin--Lu--Yau Curvature*
- **Author(s)**: Qing Xia
- **Copyright**: Copyright © 2026 Qing Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12125 (`arXiv:2609.12125v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in `Curvature-Distortion_Numbers_of_Graphs__Nonnegative_Lin--Lu--Yau_Curvature.tex` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2609_12125`, exported via `Papers/arxiv_2609_12125.lean`.

General graph-theoretic and discrete Ricci curvature foundations reused by the paper are formalized as paper-independent modules in `PaperLib`:

- `PaperLib.Combinatorics.SimpleGraph.TwoCore`: 2-core of a finite graph, boundary roots of complement components, and cycle characterization of the 2-core of unicyclic graphs.
- `PaperLib.Combinatorics.GraphCurvature.WeightedRicci`: weighted Lin–Lu–Yau curvature on locally finite simple graphs via the Münch–Wojciechowski dual 1-Lipschitz formulation, scale invariance, isomorphism invariance, and local Lipschitz continuity.
- `PaperLib.Combinatorics.GraphCurvature.TreeLikeEdge`: tree-like edges (no containing cycle of length ≤ 5), exact weighted curvature formula, nonnegativity and zero-curvature inequalities, and leaf-edge specialization.

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2609_12125.Defs` | Curvature-distortion numbers (`weightDistortion`, `generalDistortionNumber`, `llyDistortion`), scale/isomorphism invariance (Lemma 2.1), continuity (Lemma 2.2), tree-like formulas (Lemma 2.3), finite attainment (Proposition 2.5), distortion map `distortionMap`, one-outgoing-edge property (Lemma 2.7), and monotone iteration (Lemma 2.8). |
| `Papers.arxiv_2609_12125.TreeFixedPoint` | Rooted subtree positive-weight extension (Lemma 3.3) and finite-tree canonical fixed-point theorem (Theorem 1.3). |
| `Papers.arxiv_2609_12125.ForestObstruction` | Forest obstruction (Theorem 1.1), seven-vertex counterexample to sufficiency (Example 3.1), and cycle/edge-count consequences (Corollary 3.2). |
| `Papers.arxiv_2609_12125.CoreReduction` | Compressed 2-core `coreHat`, boundary weight aggregation (Lemma 3.4), exact 2-core reduction (Theorem 1.2), strict interior boundary extension (Corollary 3.5), and unicyclic classification (Corollary 3.6). |
| `Papers.arxiv_2609_12125.TreeExamples` | Exact distortion formulas for double stars (Example 4.1) and three-center trees (Example 4.2). |
| `Papers.arxiv_2609_12125.Suppression` | One-vertex degree-2 suppression (`suppressVertex`) and distortion monotonicity (Lemma 4.3). |
| `Papers.arxiv_2609_12125.TwoSuppression` | Canonical 2-suppression (`twoSuppression`, Theorem 1.4) and strict decrease on `ST_{2,1}` (Example 4.4). |
| `Papers.arxiv_2609_12125.BranchBound` | Strong rooted load (Lemma 4.5), terminal configuration (Lemma 4.6), reduced and general branch-vertex bounds (Proposition 4.7, Theorem 1.5), and sharpness remarks (Remark 4.8). |
| `Papers.arxiv_2609_12125.InfiniteExhaustion` | Infinite-tree restriction (Lemma 5.1), bounded fixed-point criterion (Lemma 5.2), and finite-subtree exhaustion (Lemma 5.3). |
| `Papers.arxiv_2609_12125.InfiniteRayEnds` | Degree-two rays, double rays, attached-ray trees, Halin–Diestel end counts, sufficiency for finite distortion, and ray rigidity (Lemma 5.5). |
| `Papers.arxiv_2609_12125.InfiniteFixedPoint` | Uniqueness of bounded normalized fixed points, optimal-weight uniqueness, and full-sequence exhaustion convergence in the double-ray and attached-ray regimes. |
| `Papers.arxiv_2609_12125.InfiniteEnds` | Infinite branch-vertex bound (Lemma 5.4), complete infinite-tree classification (Theorem 1.7), and unconditional fixed-point / exhaustion theorem (Theorem 1.6). |
| `Papers.arxiv_2609_12125.NonUniquenessExample` | Six-vertex graph exhibiting a continuum of normalized optimal weights (Remark 5.6). |
| `Papers.arxiv_2609_12125.TreeLikeComparison` | Tree-like subgraph comparison (Theorem 1.8), non-monotonicity counterexample `ST_{2,2} ⊂ K_6` (Remark 6.1), edgewise degree bound (Corollary 6.2), global improvement (Remark 6.4), and finite high-girth classification (Corollary 6.6). |
| `Papers.arxiv_2609_12125.TreeLikeSkeleton` | Componentwise canonical weight domination (Proposition 6.3), skeleton component topology (Corollary 6.5), and infinite high-girth classification (Corollary 6.7). |

## Source Correspondence

| Paper Result | Lean Declaration (`Papers.arxiv_2609_12125.*`) |
| --- | --- |
| Theorem 1.1 (Forest obstruction) | `forest_or_cycle_of_isAdmissibleWeight`, `forest_or_cycle_of_llyDistortion_lt_top` |
| Theorem 1.2 (Exact 2-core reduction) | `llyDistortion_lt_top_iff_coreHat` |
| Theorem 1.3 (Finite-tree fixed-point formula) | `existsUnique_distortionFixedPoint`, `canonicalTreeWeight`, `finite_tree_fixed_point_formula` |
| Theorem 1.4 (Monotonicity under 2-suppression) | `twoSuppression_isTree`, `card_branchVertexFinset_twoSuppression`, `llyDistortion_twoSuppression_le` |
| Theorem 1.5 (Branch-vertex bound) | `card_branchVertexSet_le_ceil_llyDistortion`, `card_branchVertexFinset_le_ceil_llyDistortion` |
| Theorem 1.6 (Infinite-tree canonical weight & exhaustion) | `existsUnique_boundedNormFixedPoint_of_llyDistortion_lt_top`, `canonicalInfTreeWeight`, `infinite_tree_fixed_exhaustion` |
| Theorem 1.7 (Infinite-tree end classification) | `llyDistortion_lt_top_iff_xor_doubleRay_attachedRay`, `infinite_tree_classification` |
| Theorem 1.8 (Tree-like subgraph comparison) | `llyDistortion_subgraph_le_of_edgeSet_subset_treeLike`, `llyDistortion_treeLikeSkeleton_component_le` |
| Lemma 2.1 (Scale invariance) | `weightedLinLuYau_smul_pos`, `edgeWeightedLinLuYau_smul_pos` |
| Lemma 2.2 (Continuity of weighted LLY curvature) | `locallyLipschitzOn_lly`, `continuousOn_lly` |
| Lemma 2.3 (Exact curvature on tree-like edges) | `treeLike_curvature_formula`, `treeLike_curvature_nonneg_iff`, `leaf_curvature_formula` |
| Definition 2.4 (General curvature-distortion number) | `generalDistortionNumber`, `llyDistortion` |
| Proposition 2.5 (Finite attainment) | `exists_optimal_weight_of_finite`, `llyDistortion_eq_one_iff_of_finite` |
| Definition 2.6 (Distortion map) | `compLoad`, `distortionMap`, `IsDistortionFixedPoint`, `IsDistortionFeasible` |
| Lemma 2.7 (One-outgoing-edge property) | `one_outgoing_edge`, `edgeWeightFun_lt_along_oriented` |
| Lemma 2.8 (Monotone iteration) | `monotone_iteration_converges` |
| Example 3.1 (Forest condition not sufficient) | `forestNotSufficientGraph`, `isAcyclic_treeLikeSkeleton_forestNotSufficientGraph`, `llyDistortion_forestNotSufficientGraph` |
| Corollary 3.2 (Cycle and edge-count consequences) | `cycle_has_short_cycle_edge_of_llyDistortion_lt_top`, `ncard_edgeSet_treeLikeSkeleton_le`, `cyclomaticNumber_le_ncard_nonTreeLikeEdges` |
| Lemma 3.3 (Rooted subtree positive-weight extension) | `exists_rooted_tree_extension` |
| Lemma 3.4 (Boundary weight aggregation) | `coreHatWeight`, `weightedLinLuYau_coreHat_eq` |
| Corollary 3.5 (Boundary positive-curvature extension) | `llyDistortion_lt_top_of_core_pos_on_boundary` |
| Corollary 3.6 (Unicyclic classification) | `unicyclic_llyDistortion_lt_top_iff`, `unicyclic_llyDistortion_lt_top_iff_exists`, `unicyclic_llyDistortion_eq_one_of_six_le` |
| Example 4.1 (Double stars) | `canonicalTreeWeight_doubleStar`, `llyDistortion_doubleStar`, `doubleStar_unit_weightedLinLuYau_neg` |
| Example 4.2 (Three-center trees) | `threeCenterTree`, `threeCenterTree_fixed_point_system`, `llyDistortion_threeCenterTree`, `llyDistortion_threeCenterTree_two_one` |
| Lemma 4.3 (One-vertex suppression) | `suppressVertex`, `llyDistortion_suppressVertex_le` |
| Example 4.4 (Strict decrease under 2-suppression) | `twoSuppression_doubleStar_two_one_iso`, `llyDistortion_twoSuppression_doubleStar_two_one_lt` |
| Lemma 4.5 (Strong rooted load) | `strong_rooted_load` |
| Lemma 4.6 (Terminal configuration) | `terminal_configuration` |
| Proposition 4.7 (Branch bound without degree-2 vertices) | `card_branchVertexSet_le_ceil_llyDistortion_of_no_deg_two`, `card_branchVertexFinset_le_ceil_llyDistortion_of_no_deg_two` |
| Remark 4.8 (Strict/non-strict terminal bounds & sharpness) | `branchVertexSet_ncard_sub_one_lt_llyDistortion_of_unique_max`, `branchVertexSet_ncard_le_llyDistortion_of_tie_edge`, `doubleStar_two_two_branch_sharpness`, `threeCenterTree_two_one_branch_sharpness` |
| Lemma 5.1 (Infinite subtree restriction) | `induced_subtree_weightedLinLuYau_ge`, `llyDistortion_induce_le` |
| Lemma 5.2 (Bounded fixed-point criterion) | `llyDistortion_lt_top_iff_nonempty_boundedNormFixedPoint`, `llyDistortion_eq_sInf_boundedNormFixedPoint` |
| Lemma 5.3 (Finite-subtree exhaustion) | `tendsto_llyDistortion_exhaustion`, `exists_subseq_canonicalTreeWeight_tendsto_of_llyDistortion_lt_top` |
| Lemma 5.4 (Infinite branch-vertex bound) | `finite_branchVertexSet_and_ncard_le_of_llyDistortion_lt_top` |
| Lemma 5.5 (Ray rigidity) | `edgeWeightFun_const_of_degreeTwoRay_zero_curv`, `isTie_first_edge_of_isBranchVertex_degreeTwoRay` |
| Remark 5.6 (Nonuniqueness on general graphs) | `nonUniquenessGraph`, `nonUniquenessWeight`, `llyDistortion_nonUniquenessGraph` |
| Remark 6.1 (Failure of arbitrary subgraph monotonicity) | `doubleStarTwoTwo_isContained_completeSix`, `llyDistortion_completeGraph_six_lt_doubleStar_two_two` |
| Corollary 6.2 (Degree bound along a tree-like edge) | `sqrt_deg_sub_one_mul_le_llyDistortion`, `iSup_sqrt_deg_le_llyDistortion` |
| Proposition 6.3 (Canonical weight domination on skeleton) | `compInfWeight`, `skeleton_comp_domination`, `skeleton_comp_domination_finite`, `skeleton_comp_domination_infinite` |
| Remark 6.4 (Componentwise improvement over local bound) | `threeCenterTree_two_one_edge_sqrt_le`, `two_lt_llyDistortion_threeCenterTree_two_one` |
| Corollary 6.5 (Topology of tree-like components) | `finite_distortion_skeleton_structure` |
| Corollary 6.6 (Finite high-girth classification) | `llyDistortion_cycleGraph_of_six_le`, `finite_high_girth_llyDistortion_lt_top_iff`, `finite_high_girth_llyDistortion_eq_top_of_card_lt`, `finite_high_girth_llyDistortion_lt_top_iff_of_card_eq` |
| Corollary 6.7 (Infinite high-girth classification) | `infinite_high_girth_llyDistortion_lt_top_iff` |
