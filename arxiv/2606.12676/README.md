# A Calculus of Apartness over Separoids (`arXiv:2606.12676`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Faruk Alpay and Baris Basaran, *"A Calculus of Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the Complexity of Entailment"* (`arXiv:2606.12676v1`). All 34 core definitions, lemmas, propositions, theorems, and corollaries (together with the worked examples and formalizable remarks) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional proof of the Strausz–Bracho dimension `|E| - 1` representation theorem used in Theorem 4.17.

## Source & Attribution

- **Title**: *A Calculus of Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the Complexity of Entailment*
- **Author(s)**: Faruk Alpay, Baris Basaran
- **Copyright**: Copyright © 2026 Faruk Alpay, Baris Basaran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12676v1 (`arXiv:2606.12676v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All public declarations live inside `namespace Papers.arxiv_2606_12676`:

- `Papers/arxiv_2606_12676/Defs.lean`: Disjoint pairs `𝒟(E)`, Euclidean scenes `Scene E d`, joint convex hulls `Scene.hull`, Euclidean apartness margins `margin` / `Scene.margin`, apartness separoids `ApartnessSeparoid`, acyclic separoids `AcyclicSeparoid`, the `d`-dimensional simploid `ApartnessSeparoid.simploid`, closure operator `closureRel` / `closureSeparoid`, propositional apartness language `Formula E`, semantic consequence relations `EntailsSep`, `EntailsGeo`, `EntailsDim`, geometric dimension `geomDim`, and finite presentation access models and cost tracking (`AccessModel`, `EnumCost`).
- `Papers/arxiv_2606_12676/Separation.lean`: Quantified strict hyperplane separation (`Lemma 2.3`), the three apartness laws for Euclidean scenes (`Proposition 2.4`), convexity/1-Lipschitz/maximality/minimum-formula/sublevel-set properties of Euclidean distance functions (`Lemma 4.10`), positive-margin characterization (`Lemma 4.12`), additivity failure counterexample (`Remark 2.5`), and the running 3-site scene (`Example 2.6`).
- `Papers/arxiv_2606_12676/Separoids.lean`: Cryptomorphy equivalence `apartnessEquivAcyclic : ApartnessSeparoid E ≃ AcyclicSeparoid E` (`Proposition 3.2`), closure generation and maximal-separation/minimal-Radon extremal characterizations (`Lemma 3.5`), finite access-model evaluators and step-instrumented `O(N_E)`-query / `O(N_E² · n)`-comparison enumeration bounds (`Definition 3.6`, `Proposition 3.7`), and the worked examples (`Example 4.8`, `Example 4.9`).
- `Papers/arxiv_2606_12676/Representation.lean`: One-coordinate averaging classification and rational height bounds (`Lemma 4.2`), explicit rational polytope realization in `ℝ^{|M_Σ|}` with `1 + #{P ∈ R_Σ : e ∈ supp(P)}` generators, denominators `1 ≤ q ≤ n`, numerators `|p| ≤ n(2n + 1)`, uniform bilateral margin `μ ≥ 2`, and `O(log n)` bit lengths (`Theorem 4.3`, `Proposition 3.7`), and geometric completeness / invariance (`Corollary 4.6`).
- `Papers/arxiv_2606_12676/Stability.lean`: Outer parallel enlargement `𝒞^{(r)}` and Hausdorff perturbation stability (`Theorem 4.13`), unconditional proof of the Strausz–Bracho dimension `|E| - 1` representation theorem (`exists_scene_dim_pred_realizing`, `geomDim_le_card_sub_one`), the constructed 2D rational scene (`Example 4.7`), and the representation position summary (`Proposition 4.5`).
- `Papers/arxiv_2606_12676/Hierarchy.lean`: Exact geometric dimension `gd(σ^d) = d` of the `d`-simploid (`Proposition 4.16`) and the strict fixed-dimension consequence hierarchy `⊨_0 supsetneq ⊨_1 supsetneq ⋯ supsetneq ⊨_{n-1} = ⋯ = ⊨_geo` via Radon witness formulas `χ_S` (`Theorem 4.17`).
- `Papers/arxiv_2606_12676/Calculus.lean`: Four-rule subsumption calculus `SC_0`, height-`≤ 3` normal form, cut admissibility, and trivial interpolation (`Definition 5.1`, `Theorem 5.2`, `Corollary 5.3`, `Remark 5.4`); Boolean Hilbert calculus `AC_E`, soundness, completeness, and computable decidability (`Definition 5.5`, `Theorem 5.6`), syntactic shadow (`Proposition 5.8`), alphabet extension invariance (`Remark 5.9`); and grade-stratified schematic presentations and conservativity (`Definition 7.1`, `Proposition 7.2`, `Theorem 7.3`, `Corollary 7.4`).
- `Papers/arxiv_2606_12676/Complexity.lean`: Extension lemma (`Lemma 6.1`) with verified and lookup-instrumented `O(|T|^2 · ℓ)` sorted consistency check (`checkExtensionSorted_iff`, `checkExtensionSorted_iff_scene`, `extensionSortedSteps_le`); explicit prefix-token encoding `encExpFormula`; `NP`-completeness of `ApartnessSAT`, `coNP`-completeness of `ApartnessVALID`, `P` membership of `PositiveEntailment`, and a verified strict linear-time two-pointer decision algorithm for sorted encodings (`Theorem 6.2`).

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace`, `convexHull`, `Convex.radon_partition` (`Mathlib.Analysis.Convex.Radon`), `Metric.infDist`, `Metric.hausdorffDist`, `AffineIndependent`, `Finset.centerMass`, `Sym2`.
- **TauCeti**: `IsCompact.convexHull` (`TauCeti.Analysis.Convex.Caratheodory`) for compactness of finite-union and finite-generator convex hulls.
- **CslibFrontier**: `Cslib.Complexity.{P, NP, coNP, NPComplete, coNPComplete, PolyTimeReducible}`, `Cslib.Complexity.mem_NP_of_subsetWitness`, `Cslib.Complexity.CookLevin.{SAT_npComplete, UNSAT_coNPComplete}`, `Cslib.PrefixParser.append_injective`, and multi-tape polynomial-time `ComputableInPolyTime` combinators.

## 1:1 Correspondence with the Source Paper

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2606_12676.*`) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (`def:scene`, L233–249) | `DisjointPair`, `Scene`, `Scene.hull`, `Scene.Apart`, `Scene.Cross` | `Defs.lean` |
| Definition 2.2 (`def:margin`, L257–262) | `margin`, `Scene.margin` | `Defs.lean` |
| Lemma 2.3 (`lem:separation`, L264–270) | `strict_separation_quantified`, `strict_separation_with_margin` | `Separation.lean` |
| Proposition 2.4 (`prop:threelaws`, L294–302) | `Scene.toApartnessSeparoid`, `entailsSep_imp_entailsGeo` | `Separation.lean` |
| Remark 2.5 (`rem:proximity`, L317–329) | `additivity_counterexample` | `Separation.lean` |
| Example 2.6 (`ex:running`, L331–352) | `runningScene`, `runningScene_relations` | `Separation.lean` |
| Definition 3.1 (`def:as`, L381–391) | `ApartnessSeparoid`, `ApartnessSeparoid.Cross`, `IsMinimalRadon`, `IsMaximalBilateral`, `maximalSeparations`, `minimalRadons` | `Defs.lean` |
| Proposition 3.2 (`prop:crypto`, L407–412) | `AcyclicSeparoid`, `apartnessEquivAcyclic` | `Defs.lean`, `Separoids.lean` |
| Definition 3.4 (`def:closure`, L446–453) | `closureRel`, `closureSeparoid` | `Defs.lean` |
| Lemma 3.5 (`lem:generation`, L455–461) | `closureSeparoid_isLeast`, `exists_maximalBilateral_dominating`, `exists_minimalRadon_dominated`, `apart_iff_closure_maximal`, `cross_iff_exists_minimalRadon` | `Separoids.lean` |
| Definition 3.6 (`def:presentations`, L480–494) | `AccessModel`, `EnumCost` | `Defs.lean` |
| Proposition 3.7 (`prop:effective`, L496–514) | `enum_from_accessModel_correct`, `enumFromAccessModelWithCost`, `enumFromAccessModelWithCost_correct`, `enumTotalQueries`, `enumTotalQueries_bounds`, `enumTotalWork`, `enumTotalWork_bounds`, `memClosureListWithCost_spec`, `memRadonListWithCost_spec`, `effective_point_and_bit_bounds` | `Separoids.lean`, `Representation.lean` |
| Definition 3.9 (`def:language`, L544–554) | `Formula`, `ApartnessSeparoid.Models`, `Scene.Models`, `EntailsSep`, `EntailsGeo`, `EntailsDim` | `Defs.lean` |
| Definition 4.1 (`def:gd`, L562–567) | `Scene.Realizes`, `geomDim` | `Defs.lean` |
| Lemma 4.2 (`lem:onecoordinate`, L571–585) | `SideType`, `achievableAverages_eq_Iic`, `achievableAverages_eq_Ici`, `achievableAverages_eq_univ`, `exists_rational_admissible_target` | `Representation.lean` |
| Theorem 4.3 (`thm:representation`, L613–627) | `EffectiveGenIdx`, `effectiveGeneratorRat`, `effectiveGenerator`, `effectiveScene`, `effective_representation` | `Representation.lean` |
| Proposition 4.5 (`prop:position`, L727–744) | `exists_scene_dim_pred_realizing`, `geomDim_le_card_sub_one`, `representation_position_summary` | `Stability.lean` |
| Corollary 4.6 (`cor:invariance`, L746–756) | `Scene.IsRationalPolytope`, `effectiveScene_isRationalPolytope`, `realizable_iff_apartness`, `entailsGeo_iff_entailsSep` | `Representation.lean` |
| Example 4.7 (`ex:construction`, L765–798) | `constructionExampleScene`, `constructionExample_realizes` | `Stability.lean` |
| Example 4.8 (`ex:radonlattice`, L826–846) | `radonLatticeSeparoid`, `radonLatticeSeparoid_structure` | `Separoids.lean` |
| Example 4.9 (`ex:largek`, L848–860) | `card_maximalSeparations_simploid` | `Separoids.lean` |
| Lemma 4.10 (`lem:distance`, L868–880) | `convexOn_infDist`, `lipschitzWith_infDist`, `le_infDist_of_lipschitzWith_one`, `infDist_anti_of_subset`, `margin_eq_isLeast_infDist_add`, `sublevel_infDist_eq_add_closedBall` | `Separation.lean` |
| Lemma 4.12 (`lem:threshold`, L908–920) | `Scene.apart_iff_margin_pos`, `Scene.margin_swap`, `Scene.margin_anti_dominates`, `Scene.margin_emptyLeft` | `Separation.lean` |
| Theorem 4.13 (`thm:stability`, L931–945) | `outerParallelScene`, `hull_outerParallelScene`, `outerParallel_effectiveScene_realizes`, `outerParallel_fullDimensional`, `hausdorff_stability` | `Stability.lean` |
| Definition 4.15 (`def:simploid`, L995–999) | `ApartnessSeparoid.simploid` | `Defs.lean` |
| Proposition 4.16 (`prop:simploid`, L1001–1003) | `simplexVertex`, `simplexScene`, `simplexScene_realizes_simploid`, `geomDim_simploid` | `Hierarchy.lean` |
| Theorem 4.17 (`thm:hierarchy`, L1024–1043) | `bipartitions`, `radonFormula`, `entailsDim_antitone`, `entailsGeo_iff_forall_entailsDim`, `radonFormula_entailsDim`, `not_radonFormula_entailsDim_succ`, `entailsDim_strict_below`, `entailsDim_eq_entailsGeo_of_ge` | `Hierarchy.lean` |
| Definition 5.1 (`def:sc0`, L1092–1106) | `SC0Deriv`, `SC0`, `SC0Deriv.IsNormalForm`, `SC0Deriv.height` | `Calculus.lean` |
| Theorem 5.2 (`thm:subsumption`, L1112–1124) | `subsumption_tfae`, `sc0_normal_form` | `Calculus.lean` |
| Corollary 5.3 (`cor:cut`, L1139–1141) | `sc0_cut_admissible` | `Calculus.lean` |
| Remark 5.4 (`rem:interpolation`, L1155–1160) | `sc0_interpolation_support` | `Calculus.lean` |
| Definition 5.5 (`def:ac`, L1162–1174) | `ACProvable` | `Calculus.lean` |
| Theorem 5.6 (`thm:completeness`, L1176–1184) | `ac_sound`, `ac_complete`, `ac_sound_complete`, `entailsSep_finset_iff_decidable`, `decidableACProvableFinset`, `decidableEntailsSepFinset`, `decidableEntailsGeoFinset` | `Calculus.lean` |
| Proposition 5.8 (`prop:shadow`, L1212–1226) | `syntactic_shadow` | `Calculus.lean` |
| Remark 5.9 (`rem:alphabet`, L1234–1243) | `satisfiable_map_iff`, `valid_map_iff` | `Calculus.lean` |
| Lemma 6.1 (`lem:extension`, L1252–1259) | `extension_lemma`, `checkExtensionSorted`, `checkExtensionSorted_iff`, `checkExtensionSorted_iff_scene`, `extensionSortedSteps`, `extensionSortedSteps_le` | `Complexity.lean` |
| Theorem 6.2 (`thm:np`, L1272–1278) | `encExpFormula`, `ApartnessSAT`, `ApartnessVALID`, `mem_apartnessSAT_iff_exists_scene`, `mem_apartnessVALID_iff_forall_scene`, `apartnessSAT_npComplete`, `apartnessVALID_coNPComplete`, `PositiveEntailment`, `positiveEntailment_mem_P`, `decidePositiveEntailmentSorted`, `decidePositiveEntailmentSorted_iff`, `positiveEntailmentSortedSteps_le` | `Complexity.lean` |
| Definition 7.1 (`def:discipline`, L1317–1331) | `Grade`, `SetTerm`, `AtomScheme`, `Formula.grade`, `FormulaScheme`, `FormulaScheme.grades`, `SideCond`, `RuleScheme`, `RuleScheme.conclGrades`, `Presentation`, `RuleScheme.IsStratified`, `Presentation.IsStratified` | `Calculus.lean` |
| Proposition 7.2 (`prop:disciplineholds`, L1333–1336) | `acPresentation`, `acPresentation_isStratified`, `mp_conclGrades`, `closedAtomRule_not_isStratified`, `sameGradeSideCond_not_isStratified`, `metaVarConcl_atomSideCond_not_isStratified` | `Calculus.lean` |
| Theorem 7.3 (`thm:conservativity`, L1352–1357) | `conservativity` | `Calculus.lean` |
| Corollary 7.4 (`cor:noforcing`, L1368–1374) | `no_boolean_forcing` | `Calculus.lean` |
