# An Infinite Family of Bipartite Hypotraceable Graphs (`arXiv:2611.23018v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sections 1–2 of Jorik Jooken's preprint
*An infinite family of bipartite hypotraceable graphs* (`arXiv:2611.23018v1`).

## Scope

- **Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  Sections 1 and 2 of `main.tex`, comprising the basic definitions and
  bipartite even-order observation (Section 1), Grötschel's 1978 question (Question 1), the
  $18$-vertex Ellingham–Horton building block $B$ and Observation 2, the $20$-vertex building block
  $D$ and Lemma 3 (Section 2.1), the center-graph admissibility criteria and combined gadget $X(S)$
  with Lemma 4 (Section 2.2), the Petersen graph matching decomposition, Observation 5, and
  Theorem 6 (Section 2.3), and the $200$-vertex graph $G_0$, ladder supergraph family $G_S$, and
  Theorem 7 parts (i)–(iii) (Section 2.4).
- **Outside scope**: Section 3 (*Open questions*), which states Open Questions 2 and 3 and outlines
  without proof a $150$-vertex bipartite hypotraceable graph constructed from graphs $K$ and $F$, is
  not formalized.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *An infinite family of bipartite hypotraceable graphs*
- **Author**: Jorik Jooken (Mathematical Institute, Leiden University; Department of Computer Science,
  KU Leuven Kulak)
- **Source preprint**: [https://arxiv.org/abs/2611.23018](https://arxiv.org/abs/2611.23018)
  (`arXiv:2611.23018v1`)
- **Copyright**: Copyright © 2026 Jorik Jooken (retained under the source license)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legalcode:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Under the CC BY 4.0 license (Section 5), the source material is
  offered as-is and without warranties of any kind.
- **Adaptation notice**: The Lean 4 modules in `Papers/arxiv-2611.23018.lean` and
  `Papers/arxiv-2611.23018/`, together with `README.md`, are an AI-generated
  formalization adapted from the source preprint.
- **Non-endorsement notice**: The original author has not reviewed or endorsed this adaptation, and
  no endorsement by the original author is implied.

## Module Overview

- [`Papers/arxiv-2611.23018.lean`](Papers/arxiv_2611_23018/): Umbrella module re-exporting all nine
  submodules.
- [`Basic.lean`](Papers/arxiv_2611_23018/Basic.lean): Definitions of `Papers.arxiv_2611_23018.IsTraceable`,
  `Papers.arxiv_2611_23018.IsHypotraceable` (`|V(G)| ≥ 3`),
  `Papers.arxiv_2611_23018.HasHamPathBetween`, `Papers.arxiv_2611_23018.HasDisjointTwoPathCover`,
  bipartite walk-parity lemmas, path gluing, and
  `Papers.arxiv_2611_23018.IsHypotraceable.even_card_of_isBipartite`.
- [`BuildingBlockB.lean`](Papers/arxiv_2611_23018/BuildingBlockB.lean): The $18$-vertex cubic bipartite Ellingham–Horton
  graph `Papers.arxiv_2611_23018.graphB`, its bipartition and involutive symmetry, and Observation 2
  (`Papers.arxiv_2611_23018.no_hamiltonianCycle_graphB_w0w1_cd`).
- [`PetersenMatching.lean`](Papers/arxiv_2611_23018/PetersenMatching.lean): Matching-cycle decomposition of
  `SimpleGraph.petersenGraph`, cyclic shifts `Papers.arxiv_2611_23018.petersenShift`, Observation 5
  (`Papers.arxiv_2611_23018.petersen_three_matching_five_cycle`,
  `Papers.arxiv_2611_23018.petersen_three_matching_not_isBipartite`), and explicit alternating
  Hamiltonian paths `Papers.arxiv_2611_23018.petersenQIn` and
  `Papers.arxiv_2611_23018.petersenQOut`.
- [`BuildingBlockD.lean`](Papers/arxiv_2611_23018/BuildingBlockD.lean): The $20$-vertex, $29$-edge building block
  `Papers.arxiv_2611_23018.graphD`, its bipartition and symmetry, and all three parts of Lemma 3
  (`lem:D`).
- [`LadderGraph.lean`](Papers/arxiv_2611_23018/LadderGraph.lean): Ladder graphs `Papers.arxiv_2611_23018.ladderGraph`
  ($L_r$, $r \ge 1$), supergraphs $L_r \le S \le K_{r,r}$
  (`Papers.arxiv_2611_23018.ladderAddEdges`), exact edge counts, and induced bipartite subgraph
  embeddings (`Papers.arxiv_2611_23018.exists_bipartite_supergraph_induce_iso`).
- [`GadgetXBasic.lean`](Papers/arxiv_2611_23018/GadgetXBasic.lean): Admissible center graph bundle
  `Papers.arxiv_2611_23018.CenterGraph` with `CenterGraph.IsAdmissible`, empty and ladder
  supergraph instances (`isAdmissible_empty`, `isAdmissible_centerGraphLadder`), and combined
  gadget `Papers.arxiv_2611_23018.xGraph` with its bipartition, vertex degrees, and edge counts.
- [`GadgetX.lean`](Papers/arxiv_2611_23018/GadgetX.lean): All three parts of Lemma 4 (`lem:X`) for
  `Papers.arxiv_2611_23018.xGraph` (terminal Hamiltonian paths, nonexistence of disjoint terminal
  two-path covers, and single-vertex deletion Hamiltonian paths).
- [`PetersenConstruction.lean`](Papers/arxiv_2611_23018/PetersenConstruction.lean): Petersen union construction
  `Papers.arxiv_2611_23018.petersenUnionGraph`, bipartiteness (`isBipartite_petersenUnionGraph`),
  degree and edge formulas, and Theorem 6 (`isHypotraceable_petersenUnionGraph`).
- [`Consequences.lean`](Papers/arxiv_2611_23018/Consequences.lean): The $200$-vertex, $310$-edge graph
  `Papers.arxiv_2611_23018.petersenEmptyGraph` ($G_0$) answering Question 1
  (`exists_isBipartite_isHypotraceable`), ladder family `Papers.arxiv_2611_23018.petersenLadderGraph`
  ($G_S$), and Theorem 7 parts (i)–(iii)
  (`exists_bipartite_hypotraceable_degFour_degThree`,
  `exists_bipartite_hypotraceable_card_edgeFinset`, `maxBipartiteHypotraceableEdges_tendsto`,
  `bipartiteHypotraceableIsoCount_asymptotic_lower`,
  `exists_bipartite_hypotraceable_induced_iso`).

## Source Correspondence

| Source (`arXiv:2611.23018v1`, `main.tex`) | Formalization Module | Key Declarations |
| --- | --- | --- |
| Sec. 1: Traceable, hypotraceable, even order | `Basic.lean` | `IsTraceable`, `IsHypotraceable`, `IsHypotraceable.even_card_of_isBipartite` |
| Sec. 1 (Question 1, Grötschel 1978) | `Consequences.lean` | `petersenEmptyGraph`, `exists_isBipartite_isHypotraceable` |
| Sec. 2.1 (`fig:B`, `obs:B`, Observation 2) | `BuildingBlockB.lean` | `graphB`, `no_hamiltonianCycle_graphB_w0w1_cd` |
| Sec. 2.1 (`lem:D`, `tab:deletedD`, Lemma 3) | `BuildingBlockD.lean` | `graphD`, `graphD_hasHamPathBetween_ab`, `graphD_disjointTwoPathCover_terminals`, `graphD_induce_ne_hasHamPathBetween_bd` |
| Sec. 2.2 (`subsec:X`, `fig:X`, `lem:X`, Lemma 4) | `GadgetXBasic.lean`, `GadgetX.lean` | `CenterGraph.IsAdmissible`, `xGraph`, `xGraph_hasHamPathBetween_terminals_iff`, `xGraph_not_hasDisjointTwoPathCover_terminals`, `xGraph_induce_ne_hasHamPathBetween_dL_dR` |
| Sec. 2.3 (`fig:Petersen`, `obs:Petersen-matching`, Observation 5) | `PetersenMatching.lean` | `petersen_three_matching_five_cycle`, `petersen_three_matching_not_isBipartite`, `petersenQIn`, `petersenQOut` |
| Sec. 2.3 (`thm:main`, Theorem 6) | `PetersenConstruction.lean` | `petersenUnionGraph`, `isBipartite_petersenUnionGraph`, `isHypotraceable_petersenUnionGraph` |
| Sec. 2.4 (`thm:edges`, Theorem 7(i)) | `LadderGraph.lean`, `Consequences.lean` | `petersenLadderGraph`, `exists_bipartite_hypotraceable_degFour_degThree`, `exists_bipartite_hypotraceable_card_edgeFinset` |
| Sec. 2.4 (`thm:asymptotics`, Theorem 7(ii)) | `Consequences.lean` | `maxBipartiteHypotraceableEdges_isLittleO`, `maxBipartiteHypotraceableEdges_tendsto`, `bipartiteHypotraceableIsoCount_asymptotic_lower` |
| Sec. 2.4 (`thm:induced`, Theorem 7(iii)) | `LadderGraph.lean`, `Consequences.lean` | `exists_bipartite_supergraph_induce_iso`, `exists_bipartite_hypotraceable_induced_iso` |
