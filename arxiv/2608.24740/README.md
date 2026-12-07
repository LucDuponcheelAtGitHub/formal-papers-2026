# Regularity Method for Hypergraphs with $4$-Cycle-Free Links (`arXiv:2608.24740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of every definition, lemma, proposition, claim, fact, and theorem in Ayush Basu, Christian Reiher, Vojtěch Rödl, and Mathias Schacht, *Regularity method for hypergraphs with $4$-cycle-free links* (`arXiv:2608.24740v1`, `sparse-removal.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems. All paper declarations live inside `namespace Papers.arxiv_2608_24740`.

## Source & Attribution

- **Title**: *Regularity method for hypergraphs with $4$-cycle-free links*
- **Author(s)**: Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht
- **Copyright**: Copyright © 2026 Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24740 (`arXiv:2608.24740v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all 28 numbered definitions, settings, lemmas, facts, claims, propositions, and theorems (Theorems 1.1, 1.2, 1.3, 5.1, 6.6; Propositions 2.3, 2.4, 2.7, 2.8; Lemmas 4.2, 4.3, 6.2; Facts 6.5, 6.7, 6.8, 6.12; Claims 4.4, 6.9, 6.10, 6.11; Definitions 2.1, 2.2, 2.5, 2.6, 6.1, 6.3; Setups 4.1, 6.4) and unnumbered definitions/bounds from `arXiv:2608.24740v1`.
- **Formalization notes**: None (`## Formalization Notes`).

## Main Theorems & Module Map

- `Papers/arxiv_2608_24740.lean`: root module importing all 16 paper modules.
- `Papers/arxiv_2608_24740/Defs.lean`: `copyCount`, tight cycles $\mathcal{C}_k$ (`tightCycle`), $\mathcal{C}_k^-$ (`tightCycleMinus`, `c7Minus`), $K_{1,2,2}$ (`k122`), vertex links (`vertexLink`), pair neighborhoods (`pairNeighborhood`), tight paths (`IsTightPath`), and $K_{1,2,2}$-free bounds (`degree_le_rpow_of_k122_free`, `card_edges_le_rpow_of_k122_free`, `copyCount_c7Minus_le_pow_four`).
- `Papers/arxiv_2608_24740/BipartiteRegularity.lean`: `bipEdgeCount`, `c4_free_bipartite_edges_le`, `IsBipartiteRegular`, `IsBipartiteEpsRegular`, and second-moment degree bounds.
- `Papers/arxiv_2608_24740/TriadPartitions.lean`: `TriadGraph`, `triadPaths`, `triadDensity`, `IsTriadRegular`, `IsTriadSelfRegular` (Def. 2.2), `VertexPairPartition`, `IsPairPartition`, `IsEquitablePartition` (Def. 2.1), `crowdedQuintuples`, `reducedQuintuples` (Def. 2.5), `IsFinerThan`, `RefinesFamily` (Def. 6.3).
- `Papers/arxiv_2608_24740/ScottPhi.lean`: Scott's truncated quadratic `scottPhi` and weighted Jensen/irregularity boost (`scottPhi_irregular_boost`).
- `Papers/arxiv_2608_24740/ConspiracyRemoval.lean`: `Quintuple`, `IsQuintupleSystem`, `Conspiracy`, `conspiracies` (Def. 2.6), `partite_removal_lemma` (Theorem 5.1), and `c7Minus_conspiracy_removal` (Proposition 2.8).
- `Papers/arxiv_2608_24740/CrowdedTriads.lean`: Section 3 slice estimate and Proposition 2.4 (`crowded_triads`, `card_biUnion_crowdedQuintuples_le`).
- `Papers/arxiv_2608_24740/CountingLemma.lean`: Section 4 `FourPartiteSetup` (Setup 4.1), Lemma 4.2 (`fourPartite_tightPath_extension`), and Lemma 4.3 (`fourPartite_tightPath_bridge`).
- `Papers/arxiv_2608_24740/CountingLemma2.lean`: Claim 4.4 (`card_reachable_pairs_half_part`) and Proposition 2.7 (`sparse_counting_c7Minus`).
- `Papers/arxiv_2608_24740/GraphRegularity.lean`: Theorem 6.6 (`multicolor_graph_regularity`) and Fact 6.7 (`step2_refinement`).
- `Papers/arxiv_2608_24740/SlicingStep.lean`: Fact 6.12 (`bipartite_slicing_lemma`, `complete_bipartite_slicing`) and Fact 6.8 (`step3_slicing`).
- `Papers/arxiv_2608_24740/SparseRegularityStep1.lean`: Definition 6.1 (`partitionIndex`), Setup 6.4 (`card_triadPaths_ge_of_equitable`), Claim 6.10 (`irregular_triad_scottPhi_boost`), Claim 6.11 (`card_irregular_bounded_triads_ge`), and Fact 6.5 (`step1_refinement`).
- `Papers/arxiv_2608_24740/SparseRegularityIndexIncrement.lean`: Claim 6.9 (`card_edges_HQ_sdiff_Hprime_le`) and Lemma 6.2 (`index_increment`).
- `Papers/arxiv_2608_24740/SparseRegularity.lean`: Proposition 2.3 (`sparse_hypergraph_regularity`).
- `Papers/arxiv_2608_24740/GraphSparseRegularity.lean` & `Papers/arxiv_2608_24740/GraphSparseRemoval.lean`: Theorem 1.1 (`hypergraph_removal_lemma`) and Theorem 1.2 (`c4_free_c5_sparse_removal`, Conlon–Fox–Sudakov–Zhao sparse $C_5$-removal via `scott_sparse_regularity_c4_free`).
- `Papers/arxiv_2608_24740/MainTheorem.lean`: Theorem 1.3 (`sparse_removal_c7Minus`) and joint non-vacuity witnesses (`sparse_removal_c7Minus_nonvacuous`, `c4_free_c5_sparse_removal_nonvacuous`).
- Reusable upstream prerequisite added to `PaperLib/`: `PaperLib.Combinatorics.HypergraphRegularity.PartiteRemoval` (`partite_removal_heterogeneous`, `IsTransversalCopy`, `transversalCopyCount`, `partite_removal_of_disjoint_parts`).
