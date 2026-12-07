# Reachability under Arc Crossing Changes (`arXiv:2608.07319v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, proposition, theorem, corollary, remark, and worked example in Bo Chen, Jinbo Geng, and Zerui Wu, *Reachability under Arc Crossing Changes* (`arXiv:2608.07319v1`, `reachability_under_arc_crossing_changes.tex`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero axiomatized claims and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Reachability under arc crossing changes*
- **Author(s)**: Bo Chen, Jinbo Geng, Zerui Wu
- **Copyright**: Copyright © 2026 Bo Chen, Jinbo Geng, Zerui Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07319 (`arXiv:2608.07319v1`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Reused Library Foundations**: Built on canonical carriers from `Mathlib`, `TauCeti.KnotTheory.{GaussCode,PDCode}`, `PaperLib.Combinatorics.Digraph.{Basic,Connectivity,Eulerian,Components,Token}`, and `PaperLib.KnotTheory.GaussCode.Planar` (including Gauss's Parity Theorem and crossing strand switching for planar Gauss codes, and the Fernandes et al. strong connectivity theorem for token digraphs).
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

| Module | Source Section / Labels | Key Declarations (`Papers.arxiv_2608_07319.*`) |
|:--- |:--- |:--- |
| [`KnotShadow.lean`](Papers/arxiv_2608_07319/KnotShadow.lean) | §2.1–2.2 | `KnotShadow`, `KnotShadow.baseDiagram`, `KnotShadow.firstOcc`, `KnotShadow.secondOcc`, `KnotShadow.IsR1Reduced`, `KnotShadow.diagram`, `toKnotShadow`, `KnotShadow.stateEquivDiagram` |
| [`MarkedWordAndCyclicArcs.lean`](Papers/arxiv_2608_07319/MarkedWordAndCyclicArcs.lean) | §2.2 & §3.1 | `KnotShadow.selectedSet`, `CrossingMark`, `KnotShadow.markedWord`, `KnotShadow.IsAlternatingState`, `KnotShadow.card_alternatingStates`, `openCyclicInterval`, `IsCyclicArc`, `AreCyclicallyConsecutive` |
| [`ArcStateDigraph.lean`](Papers/arxiv_2608_07319/ArcStateDigraph.lean) | §2.2 (`\label{def:arc-change}`, Figure `\label{fig:occurrence-encoding}`) | `arcChangeState`, `KnotShadow.arcStateDigraph`, `KnotShadow.outDegree_arcStateDigraph`, `KnotShadow.diagramArcDigraph`, `KnotShadow.arcStateDigraphIsoDiagram`, `offsetArcStateDigraphIso`, `relabelArcStateDigraphIso`, `rotateBasepointArcStateDigraphIso`, `reverseArcStateDigraphIso`, `KnotShadow.figureEight` |
| [`StateParityAndPredecessors.lean`](Papers/arxiv_2608_07319/StateParityAndPredecessors.lean) | §3 & §3.1 | `stateParity`, `KnotShadow.diagramParity`, `parityFinset`, `card_parityFinset`, `KnotShadow.sourceParityFinset`, `KnotShadow.nonSourceParityFinset`, `KnotShadow.adj_arcChangeState_iff`, `KnotShadow.inDegree_arcStateDigraph_eq_sum`, `KnotShadow.inDegree_figureEight_one_zero_zero_zero` |
| [`SourceStates.lean`](Papers/arxiv_2608_07319/SourceStates.lean) | §1 & §3.2 | `KnotShadow.isAlternatingState_of_isSource`, `KnotShadow.IsR1Reduced.three_le_of_pos`, `KnotShadow.HasForbiddenFiveBlock`, `KnotShadow.inDegree_pos_iff_hasForbiddenFiveBlock`, `KnotShadow.adj_symm_of_isAlternatingState`, `KnotShadow.isSource_arcStateDigraph_iff`, `KnotShadow.isSourceDiagram_iff`, `KnotShadow.card_sourceDiagrams_le_two` |
| [`CrossingDigraph.lean`](Papers/arxiv_2608_07319/CrossingDigraph.lean) | §3.3 | `deltaShift`, `diffSupport`, `hammingLayer`, `KnotShadow.crossingDigraph`, `KnotShadow.outDegree_crossingDigraph`, `KnotShadow.inDegree_crossingDigraph`, `KnotShadow.isStronglyConnected_crossingDigraph` |
| [`LayerConnectivity.lean`](Papers/arxiv_2608_07319/LayerConnectivity.lean) | §3.3 | `KnotShadow.semiArcLayerDigraph`, `KnotShadow.tokenLayerIso`, `KnotShadow.isStronglyConnected_semiArcLayerDigraph`, `KnotShadow.isStronglyConnected_induce_hammingLayer`, `KnotShadow.toSCC_eq_of_mem_internal_hammingLayers` |
| [`StrongComponents.lean`](Papers/arxiv_2608_07319/StrongComponents.lean) | §3 | `KnotShadow.six_le_card_nonSourceParityFinset`, `KnotShadow.sinkSCC`, `KnotShadow.scc_carrier_classification`, `KnotShadow.isSink_sinkSCC`, `KnotShadow.condensation_adj_toSCC_iff`, `KnotShadow.card_singleton_source_sccs_le_two` |
| [`ReachabilityAndCounts.lean`](Papers/arxiv_2608_07319/ReachabilityAndCounts.lean) | §1 & §3.4 | `KnotShadow.reflTransGen_arcStateDigraph_iff`, `KnotShadow.reflTransGen_diagramArcDigraph_iff`, `KnotShadow.reachable_another_diagram_iff`, `KnotShadow.wccEquivZModTwo`, `KnotShadow.card_wcc_arcStateDigraph`, `KnotShadow.sccEquivSumSources`, `KnotShadow.card_scc_arcStateDigraph`, `KnotShadow.card_finset_sinkSCC`, `KnotShadow.stateParity_sources_eq_iff_even` |
| [`LowCrossings.lean`](Papers/arxiv_2608_07319/LowCrossings.lean) | §3.1 Remark 3.2 & §3.4 | `KnotShadow.sum_choose_arcOvercrossingCount_le_inDegree`, `KnotShadow.sum_choose_arcOvercrossingCount_figureEight_lt_inDegree`, `KnotShadow.reidemeisterEquiv_unknot_of_one`, `KnotShadow.reidemeisterEquiv_unknot_of_two`, `KnotShadow.trefoilShadow`, `KnotShadow.nonempty_iso_arcStateDigraph_trefoilShadow`, `KnotShadow.reidemeisterEquiv_trefoilShadow_evenUnderAltState`, `KnotShadow.reidemeisterEquiv_trefoilShadow_oddUnderAltState`, `KnotShadow.reidemeisterEquiv_trefoilShadow_nonAlt_unknot`, `KnotShadow.card_scc_trefoilShadow` |
| [`Examples.lean`](Papers/arxiv_2608_07319/Examples.lean) | §3.4 | `KnotShadow.twoTrefoilShadow`, `KnotShadow.sourceFinset_twoTrefoilShadow_eq_empty`, `KnotShadow.elevenCrossingShadow`, `KnotShadow.elevenSourceState`, `KnotShadow.sourceFinset_elevenCrossingShadow`, `KnotShadow.sourceFinset_figureEight`, `KnotShadow.card_scc_figureEight` |
| [`../arxiv-2608.07319.lean`](Papers/arxiv_2608_07319/) | Root export | Re-exports all eleven modules under `Papers.arxiv_2608_07319` |
