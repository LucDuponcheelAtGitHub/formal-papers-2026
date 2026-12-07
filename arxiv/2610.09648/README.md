# Lean 4 Formalization of `arXiv:2610.09648v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, and Ruilin Zheng, *"An asymptotically tight bound on oriented diameter"* (`arXiv:2610.09648v1`, `math.CO`, October 2026).

## Main Result

Every finite connected bridgeless simple graph $G$ of diameter $d$ admits a strongly connected orientation of diameter at most $\lceil d^2 / 2 \rceil + d + 18$:

- [`Papers.arxiv_2610_09648.thm_main`](Papers/arxiv_2610_09648/Rebuilding.lean):
  `G.orientedDiam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18`
- [`Papers.arxiv_2610_09648.thm_main_orientation`](Papers/arxiv_2610_09648/Rebuilding.lean):
  `∃ D : Digraph V, D.IsOrientationOf G ∧ D.IsStronglyConnected ∧ D.diam ≤ ⌈(G.diam : ℝ) ^ 2 / 2⌉₊ + G.diam + 18`
- [`Papers.arxiv_2610_09648.thm_main_nonvacuous`](Papers/arxiv_2610_09648/Rebuilding.lean):
  Unconditional non-degenerate witness on the complete graph $K_3$ (`SimpleGraph (Fin 3)`).

## Source-to-Lean Correspondence

| Paper Item | Source Label & Location | Lean Declaration(s) | Module |
| --- | --- | --- | --- |
| Theorem 1.1 | `\label{thm:main}` (`new.tex:51–56`) | `thm_main`, `thm_main_orientation`, `thm_main_nonvacuous` | [`Rebuilding.lean`](Papers/arxiv_2610_09648/Rebuilding.lean) |
| Section 2 Parameters & Partition | `new.tex:70–76` | `radNat`, `halfDiam`, `diamParity`, `excessRad`, `quadBound`, `critIdx`, `partThreshold`, `partX`, `partY`, `potential`, `quadBound_eq_ceil` | [`Setup.lean`](Papers/arxiv_2610_09648/Setup.lean) |
| Lemma 2.1 | `\label{lem:central-core}` (`new.tex:77–83`) | `central_core`, `initialAlignedTrees` | [`CentralCore.lean`](Papers/arxiv_2610_09648/CentralCore.lean) |
| Lemma 2.2 | `\label{lem:shallow-attachments}` (`new.tex:115–117`) | `initialCore_dist_of_source_shallow`, `initialCore_dist_of_target_shallow`, `initialCore_dist_of_both_shallow`, `initialCore_dist_critPair` | [`CentralCore.lean`](Papers/arxiv_2610_09648/CentralCore.lean) |
| Edge Covering Radius | `new.tex:127` | `edgeCoverRadius`, `edgeCoverRadius_le_iff` | [`CentralCore.lean`](Papers/arxiv_2610_09648/CentralCore.lean) |
| Lemma 2.3 | `\label{lem:axis-choice}` (`new.tex:129–132`) | `axis_choice_of_one_le_excessRad`, `axis_choice_of_odd` | [`CentralCore.lean`](Papers/arxiv_2610_09648/CentralCore.lean) |
| Lemma 2.4 | `\label{lem:edge-cover}` (`new.tex:146–148`) | `lem_edge_cover`, `lem_edge_cover_orientation` | [`RadiusAndEdgeCover.lean`](Papers/arxiv_2610_09648/RadiusAndEdgeCover.lean) |
| Lemma 3.1 | `\label{lem:auxiliary-attachments}` (`new.tex:159–163`) | `compAuxGraph_isAmbientAux`, `compAuxGraph_dist_ordVert`, `compAuxGraph_ecc_le_of_partX`, `compAuxGraph_ecc_le_of_partY`, `restoreGlobalOrientation_isStronglyConnected` | [`ComponentAux.lean`](Papers/arxiv_2610_09648/ComponentAux.lean), [`AmbientRestore.lean`](Papers/arxiv_2610_09648/AmbientRestore.lean) |
| Theorem 3.2 | `\label{thm:radius}` (`new.tex:174–176`) | `thm_radius` | [`RadiusAndEdgeCover.lean`](Papers/arxiv_2610_09648/RadiusAndEdgeCover.lean) |
| Section 3 Depth/Arm Bounds | `new.tex:185–194` | `boundC`, `boundI`, `boundW`, `boundA`, `boundF` | [`RootedGraph.lean`](Papers/arxiv_2610_09648/RootedGraph.lean) |
| Lemma 3.3 | `\label{lem:rooted-orientations}` (`new.tex:195–201`) | `rootedOrient_spec`, `rootedOrient_case3_extra` | [`RootedOrientations.lean`](Papers/arxiv_2610_09648/RootedOrientations.lean) |
| Lemma 3.4 | `\label{lem:positive-root-path}` (`new.tex:251–253`) | `lem_positive_root_path` | [`RootedShortcuts.lean`](Papers/arxiv_2610_09648/RootedShortcuts.lean) |
| Lemma 3.5 | `\label{lem:ambient-savings}` (`new.tex:272–274`) | `lem_ambient_savings` | [`RootedSavings.lean`](Papers/arxiv_2610_09648/RootedSavings.lean) |
| Lemma 3.6 | `\label{lem:positive-attachment-path}` (`new.tex:305–307`) | `lem_positive_attachment_path` | [`RootedShortcuts.lean`](Papers/arxiv_2610_09648/RootedShortcuts.lean) |
| Lemma 3.7 | `\label{lem:independent-root-step}` (`new.tex:327–331`) | `lem_independent_root_step` | [`IndependentStep.lean`](Papers/arxiv_2610_09648/IndependentStep.lean) |
| Lemma 4.1 | `\label{lem:tail-estimates}` (`new.tex:352–362`) | `lem_tail_estimates` | [`CoreSaving.lean`](Papers/arxiv_2610_09648/CoreSaving.lean) |
| Lemma 4.2 | `\label{lem:initial-estimate}` (`new.tex:389–402`) | `lem_initial_estimate`, `lem_initial_estimate_edge_cover`, `initialCoreState` | [`JoiningPaths.lean`](Papers/arxiv_2610_09648/JoiningPaths.lean) |
| Lemma 5.1 | `\label{lem:farthest-extraction}` (`new.tex:442–444`) | `lem_farthest_extraction` | [`FarthestExtraction.lean`](Papers/arxiv_2610_09648/FarthestExtraction.lean) |
| Lemma 5.2 | `\label{lem:rebuilt-core}` (`new.tex:475–482`) | `rebuilt_core`, `rebuiltCore_tree_bounds`, `rebuiltAlignedTrees` | [`RebuiltCore.lean`](Papers/arxiv_2610_09648/RebuiltCore.lean) |
| Lemma 5.3 | `\label{lem:rebuilt-distances}` (`new.tex:510–512`) | `rebuiltCore_dist_le`, `rebuiltCore_dist_of_source_shallow`, `rebuiltCore_dist_of_target_shallow`, `rebuiltCore_dist_of_both_shallow`, `rebuiltCore_dist_critPair`, `rebuiltCore_dist_of_odd_both_shallow`, `rebuiltCore_dist_of_odd_critPair` | [`RebuiltCore.lean`](Papers/arxiv_2610_09648/RebuiltCore.lean) |
| Lemma 5.4 | `\label{lem:rebuilt-estimate}` (`new.tex:548–550`) | `lem_rebuilt_estimate`, `rebuiltCoreState` | [`Rebuilding.lean`](Papers/arxiv_2610_09648/Rebuilding.lean) |

## Module Structure

- Umbrella module: [`Papers/arxiv_2610_09648.lean`](Papers/arxiv_2610_09648/)
- Section 2 & shared parameters: [`Setup.lean`](Papers/arxiv_2610_09648/Setup.lean), [`CoreBuilder.lean`](Papers/arxiv_2610_09648/CoreBuilder.lean), [`CentralCore.lean`](Papers/arxiv_2610_09648/CentralCore.lean), [`RadiusAndEdgeCover.lean`](Papers/arxiv_2610_09648/RadiusAndEdgeCover.lean)
- Section 3 rooted multigraph recursion & ambient savings: [`RootedGraph.lean`](Papers/arxiv_2610_09648/RootedGraph.lean), [`RootedTree.lean`](Papers/arxiv_2610_09648/RootedTree.lean), [`RootedColoring.lean`](Papers/arxiv_2610_09648/RootedColoring.lean), [`RootedTreeColor.lean`](Papers/arxiv_2610_09648/RootedTreeColor.lean), [`RootedSimpleChildren.lean`](Papers/arxiv_2610_09648/RootedSimpleChildren.lean), [`RootedSubUChild.lean`](Papers/arxiv_2610_09648/RootedSubUChild.lean), [`RootedSubUGlue.lean`](Papers/arxiv_2610_09648/RootedSubUGlue.lean), [`RootedSubURestore.lean`](Papers/arxiv_2610_09648/RootedSubURestore.lean), [`RootedSimpleGlue.lean`](Papers/arxiv_2610_09648/RootedSimpleGlue.lean), [`RootedOrientationsDef.lean`](Papers/arxiv_2610_09648/RootedOrientationsDef.lean), [`RootedOrientations.lean`](Papers/arxiv_2610_09648/RootedOrientations.lean), [`RootedShortcuts.lean`](Papers/arxiv_2610_09648/RootedShortcuts.lean), [`ComponentAux.lean`](Papers/arxiv_2610_09648/ComponentAux.lean), [`AmbientRestore.lean`](Papers/arxiv_2610_09648/AmbientRestore.lean), [`JoiningAlgebra.lean`](Papers/arxiv_2610_09648/JoiningAlgebra.lean), [`RootedSavings.lean`](Papers/arxiv_2610_09648/RootedSavings.lean), [`IndependentSubU.lean`](Papers/arxiv_2610_09648/IndependentSubU.lean), [`IndependentOrient.lean`](Papers/arxiv_2610_09648/IndependentOrient.lean), [`IndependentSelection.lean`](Papers/arxiv_2610_09648/IndependentSelection.lean), [`IndependentStep.lean`](Papers/arxiv_2610_09648/IndependentStep.lean)
- Section 4 path joining & initial estimate: [`CoreSaving.lean`](Papers/arxiv_2610_09648/CoreSaving.lean), [`JoiningPaths.lean`](Papers/arxiv_2610_09648/JoiningPaths.lean)
- Section 5 extraction, rebuilding & main theorem: [`RebuiltCore.lean`](Papers/arxiv_2610_09648/RebuiltCore.lean), [`ExtractionSetup.lean`](Papers/arxiv_2610_09648/ExtractionSetup.lean), [`FarthestExtraction.lean`](Papers/arxiv_2610_09648/FarthestExtraction.lean), [`Rebuilding.lean`](Papers/arxiv_2610_09648/Rebuilding.lean)
- Supporting paper-independent multigraph and orientation metric libraries: [`PaperLib/Combinatorics/Graph/Metric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Graph/Metric.lean), [`PaperLib/Combinatorics/SimpleGraph/Multigraph/Metric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/Multigraph/Metric.lean), [`PaperLib/Combinatorics/Digraph/OrientationMetric.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/OrientationMetric.lean)

## Formalization Notes

None. Every compiled theorem, lemma, and proof in `arXiv:2610.09648v1` is formalized directly and unconditionally with zero `sorry`s.

## Source & Attribution

- **Title:** *An asymptotically tight bound on oriented diameter*
- **Authors:** Jiangdong Ai, Yaojun Chen, Yaokun Feng, Hui Lei, Jifu Lin, Zijian Ren, Xiaolin Wang, Ruilin Zheng
- **Source:** `https://arxiv.org/abs/2610.09648` (`arXiv:2610.09648v1`, `math.CO`, 2026)
- **Copyright:** Copyright (c) 2026 the author(s)
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, `https://creativecommons.org/licenses/by/4.0/`)
- **Legal Code:** `https://creativecommons.org/licenses/by/4.0/legalcode`
- **Warranty Disclaimer:** Distributed without warranties of any kind (see Section 5 of the CC BY 4.0 Legal Code).
- **Adaptation Statement:** This directory contains an adapted work (AI-generated Lean 4 formalization) translating the mathematical statements and proofs of the source paper into Lean 4.
- **Non-Endorsement:** No endorsement by the original authors or arXiv is implied.
