# Recursive Upper Bounds for the Vertex Online Ramsey Game with Applications to Hypergraph Ramsey Numbers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dániel Dobák and Eion Mulrenin, *"Recursive upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey numbers"* (`arXiv:2605.16607`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems.

## Formalization Notes

Source: Dániel Dobák and Eion Mulrenin, *"Recursive upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey numbers"*, `arXiv:2605.16607` (`https://arxiv.org/abs/2605.16607`).

None.

## Source & Attribution

- **Title**: *Recursive upper bounds for the vertex online Ramsey game with applications to hypergraph Ramsey numbers*
- **Author(s)**: Dániel Dobák, Eion Mulrenin
- **Copyright**: Copyright © 2026 Dániel Dobák, Eion Mulrenin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16607 (`arXiv:2605.16607v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, constructions, lemmas, claims, theorems, and corollaries in `paper.tex` (`arXiv:2605.16607`) are formalized inside `namespace Papers.arxiv_2605_16607` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `PaperLib.Combinatorics.Ramsey` carriers (`Finset.hypergraphRamsey`, `Finset.hypergraphRamsey₂`, `Finset.VertexOnlineStrategy`, `Finset.BuilderWinsWithin`, `Finset.vertexOnlineRamsey`, and `Finset.vertexOnlineRamsey₂`). The open sub-binomial vertex online Ramsey problem (Problem 7) is formalized as an equivalence with `Finset.VertexOnlineSubbinomialConjecture` and a conditional step-down theorem taking `Finset.VertexOnlineSubbinomialConjecture` as an explicit hypothesis; all other results hold unconditionally under standard Lean axioms (with Corollary 3 stated for all `0 < δ`, generalizing the paper's `δ ∈ (0, 1]` hypothesis).

### Module Map

- **Shared `PaperLib` prerequisites**:
  - `PaperLib/Combinatorics/Ramsey/VertexOnline.lean`: formal round-tree execution semantics of the $q$-color $k$-uniform vertex online Ramsey game, monochromatic clique detection, static-coloring correspondence, `Finset.BuilderWinsWithin`, `Finset.vertexOnlineRamsey`, and `Finset.vertexOnlineRamsey₂`.
  - `PaperLib/Combinatorics/Ramsey/VertexOnlineBounds.lean`: complete-clique Builder strategy, attainment of `Finset.vertexOnlineRamsey`, trivial binomial upper and lower bounds, the Conlon–Fox–Sudakov (2010) two-uniform vertex online Ramsey upper bound (`Finset.vertexOnlineRamsey₂_two_le_cfs`), and the canonical `Prop` definition `Finset.VertexOnlineSubbinomialConjecture`.
- **Paper modules (`Papers/arxiv_2605_16607.lean`)**:
  - `Papers/arxiv_2605_16607/SubroutineDefs.lean`: vertex color words $\Phi(v_i)$ (`vertexLabel`), minimal prefix-matching active-vertex selection (`nextActiveVertex?`), index-lifting maps (`liftActiveSubset`, `liftIndexSubset`), round transcripts (`IsSubRoundTranscript`, `IsPartialTranscript`), $(k - 1)$-edge reconstruction (`subPastToSubEdges`), and the auxiliary sub-game Painter $\Delta_j$ (`auxSubPainter`).
  - `Papers/arxiv_2605_16607/SubroutineStrategy.lean`: Section 2 recursive $(k - 1)$-uniform subroutine strategy (`subroutineStrategy`), round-nonpass legality (`isLegalVertexOnlineStrategy_subroutineStrategy`), single-round execution summary (`subroutineFinalState`), and single-round edge/prefix correspondence.
  - `Papers/arxiv_2605_16607/SubroutineReplay.lean`: sub-game replay simulation of the $(k - 1)$-uniform strategy against `auxSubPainter` and per-round `< m` / `≤ m` edge-query bounds (`subroutineFinalState_cur_length_lt_of_not_won`, `subroutineFinalState_cur_length_le_of_won`).
  - `Papers/arxiv_2605_16607/MainLemma.lean`: deterministic multi-round game replay (`roundState`, `playVertexOnlineGame_subroutineStrategy_cases`), Lemma 4 (`\label{lem: main}`: `mainLemma_subPast_active_eq`, `mainLemma_edge_iff`), Claim 5 (`\label{clm: endgame}`: `endgame_of_cur_length_ge`), and Claim 6 (`\label{clm: injection}`: `vertexLabel_injOn_roundPast`, `vertexLabel_roundPast_length_le_sub_one`).
  - `Papers/arxiv_2605_16607/OnlineBound.lean`: geometric-sum and word-counting bounds, Section 2 $q$-color main theorem (`builderWinsWithin_subroutineStrategy`, `hypergraphRamsey_le_pow_vertexOnlineRamsey`, `vertexOnlineRamsey_le_mul_pow`, `vertexOnlineRamsey_le_rpow_logb`), two-color Theorem 1 (`\label{thm: online bound}`: `hypergraphRamsey₂_le_two_pow_vertexOnlineRamsey₂`, `vertexOnlineRamsey₂_le_mul_two_pow`, `vertexOnlineRamsey₂_le_two_rpow_asymptotic`, `onlineBoundRelErr_tendsto_zero`), and the 3-uniform Conlon–Fox–Sudakov bound (`hypergraphRamsey₂_three_le_cfs`).
  - `Papers/arxiv_2605_16607/Corollaries.lean`: base-$2$ exponential tower function $T_i(x)$ (`tower`), Corollary 2 (`\label{cor: quantitative-bound}`: `hypergraphRamsey₂_le_tower_explicit`, `cor_quantitative_bound`), $q$-color and two-color Corollary 3 (`\label{cor: recursive-improvement q-color}` / `\label{cor: recursive-improvement}`: `cor_recursive_improvement_multicolor`, `cor_recursive_improvement`), Problem 7 conditional step-down consequence (`problem7_iff_vertexOnlineSubbinomialConjecture`, `hypergraphRamsey₂_sub_erdos_rado_of_subbinomial`), and non-degenerate intended-domain witnesses (`cor_quantitative_bound_witness`, `cor_recursive_improvement_witness`).
