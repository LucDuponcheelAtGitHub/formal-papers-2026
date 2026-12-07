# Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Sergey Ivanov
- **Source**: `arXiv:2609.00394v1` (`Long_Pseudosimilarity_Chains_Ivanov_v2.tex`)
- **Umbrella Module**: `Papers.arxiv_2609_00394` (`Papers/arxiv_2609_00394.lean`)
- **Axiom Footprint**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture or preprint hypotheses.

## Scope & Overview

This directory formalizes the mathematical definitions, constructions, examples, lemmas, theorems, and corollaries of Sergey Ivanov, *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions* (`arXiv:2609.00394v1`), inside `namespace Papers.arxiv_2609_00394` under standard Lean axioms:

- **Active pseudosimilarity chains, depth, and the $n - 7$ upper bound (Section 2)**: recursive vertex-deletion sequences in which each deleted vertex possesses a pseudosimilar mate in the current induced subgraph, the graph parameter $\mathrm{psd}(G)$, the extremal function $\mathrm{PS}(n) = \max_{|V(G)| = n} \mathrm{psd}(G)$, and the upper bound $\mathrm{PS}(n) \le n - 7$ deduced from the classical eight-vertex lower bound for pseudosimilar pairs.
- **Sliding-gap removal-similarity and join padding (Sections 2 & 5)**: removal-similarity of gap endpoints along a broken cyclic automorphism orbit (`Lemma 2.2`) and preservation of pseudosimilarity and active chains under joining with a complete graph $K_t$ when intermediate stages have no universal vertices (`Lemma 5.3`).
- **Cyclic clocks, the $17$-vertex example, and one-clock chains (Sections 3 & 4)**: the $2m$-vertex cyclic clock $Q_m$ with $\mathrm{Aut}(Q_m) \cong C_m$ for $m \ge 6$ (`Lemma 4.1`), the linear-depth one-clock family $G_i = H_m - \{x_0, \ldots, x_{i-1}\}$ (`Theorem 4.2`), and its smallest $m = 6$ instance on $17$ vertices and $29$ edges (`Example 3.1` and `Figure 1`).
- **Two-clock chains, square-root sequence, and uniform asymptotic depth (Section 5)**: the two-clock construction $H_{p,q}$ for coprime $p, q \ge 6$ (`Theorem 5.1`), specialization to $p = m, q = m + 1$ yielding connected asymmetric graphs on $n_m = m^2 + 5m + 1$ vertices with $\mathrm{psd}(G) = n_m - O(\sqrt{n_m})$ (`Corollary 5.2`), and clique-join padding yielding connected $n$-vertex graphs with $\mathrm{psd}(G) \ge n - C\sqrt{n}$ for all sufficiently large $n$ (`n ≥ 67`, `C = 7`) and $\lim_{n \to \infty} \mathrm{PS}(n)/n = 1$ (`Theorem 5.4`).
- **Many-clock chains and polylogarithmic deficit (Section 6)**: the $r$-clock Chinese-remainder construction for $r \ge 4$ pairwise coprime moduli $m_1, \ldots, m_r \ge 6$ (`Theorem 6.1`), and specialization to the first $r$ primes at least $7$ yielding an infinite sequence of connected asymmetric graphs of strictly increasing orders whose active chains have connected asymmetric intermediate stages and deficit $|V(G)| - \mathrm{psd}(G) = O\bigl((\log |V(G)|)^2 / \log\log |V(G)|\bigr)$ (`Corollary 6.2`).

Sections 7 and 9 contain qualitative discussion and concluding remarks, and Section 8 poses three open research questions (`Problems 8.1–8.3`), which are open problems rather than theorems of the paper.

## Module Architecture

### Reusable Library Prerequisites (`PaperLib/`)

- `PaperLib/Combinatorics/SimpleGraph/Pseudosimilarity/Basic.lean`: simple-graph vertex similarity (`SimpleGraph.IsSimilar`), removal-similarity (`SimpleGraph.IsRemovalSimilar`), pseudosimilarity (`SimpleGraph.IsPseudosimilar`), pseudosimilar mates (`SimpleGraph.HasPseudosimilarMate`), induced-complement card isomorphisms (`SimpleGraph.Iso.induceComplOfBij`, `SimpleGraph.Iso.induceComplInsert`), degree/complement/isomorphism invariance, and complete/empty graph benchmarks.
- `PaperLib/Combinatorics/SimpleGraph/Pseudosimilarity/SmallGraphs.lean`: proof that no finite simple graph on at most $7$ vertices admits a pair of pseudosimilar vertices (`SimpleGraph.not_isPseudosimilar_of_card_le_seven`, `SimpleGraph.not_hasPseudosimilarMate_of_card_le_seven`) together with the sharp $8$-vertex asymmetric witness (`SimpleGraph.hararyPalmerEightGraph`, `SimpleGraph.hararyPalmerEightGraph_isAsymmetric`, `SimpleGraph.hararyPalmerEightGraph_isPseudosimilar`).

### Paper Formalization (`Papers/arxiv_2609_00394/`)

| Paper Source Item (`Long_Pseudosimilarity_Chains_Ivanov_v2.tex`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2609_00394`) |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 | `Defs.lean` | `deletedPrefix`, `deletedFirst`, `IsActivePseudosimilarChain`, `pseudosimilarityDepth`, `maxPseudosimilarityDepth` |
| Section 2, Equation (1) & Appendix A.1 | `Defs.lean` | `pseudosimilarityDepth_le_sub_seven`, `maxPseudosimilarityDepth_le_sub_seven`, `maxPseudosimilarityDepth_coe_le_sub_seven`, `maxPseudosimilarityDepth_eight` |
| Section 2, Lemma 2.2 (`lem:sliding-gap`) & Appendix A.2 | `SlidingGap.lean` | `slidingGapDeleted`, `isRemovalSimilar_slidingGap`, `slidingGapFirstStageIso`, `slidingGapStageIso` |
| Section 3, Example 3.1 (`ex:seventeen`), Figure 1 & Appendix A.3 | `OneClock.lean` | `seventeenVertexGraph`, `seventeenVertexGraph_card_verts`, `seventeenVertexGraph_card_edges`, `seventeenVertexStageIso`, `seventeenVertexActiveChain_isActive`, `seventeenVertexGraph_stage_connected_and_isAsymmetric`, `seventeenVertexGraph_stage_isPseudosimilar`, `seventeenVertexGraph_depth_ge` |
| Section 4, Lemma 4.1 (`lem:clock-aut`) & Appendix A.4 | `Clock.lean` | `clockGraph`, `clockRotation`, `clockAutMulEquiv`, `clockAut_zpowers_eq_top`, `orderOf_clockRotation_one` |
| Section 4, Theorem 4.2 (`thm:one-clock`) & Appendix A.5 | `OneClock.lean` | `oneClockAmbient`, `oneClockRotation`, `oneClockStage`, `oneClockStage_connected`, `oneClockStage_isAsymmetric`, `oneClockStage_isPseudosimilar`, `oneClockStage_one_card`, `oneClockStage_activeChain_isActive`, `oneClockStage_one_depth_ge` |
| Section 5, Theorem 5.1 (`thm:two-clock`) & Appendix A.6 | `TwoClock.lean` | `twoClockAmbient`, `twoClockRotation`, `orderOf_twoClockRotation_one`, `twoClockStage`, `twoClockStage_connected_and_isAsymmetric`, `twoClockStage_isPseudosimilar`, `twoClockStage_one_card`, `twoClockStage_activeChain_isActive`, `twoClockStage_one_depth_ge` |
| Section 5, Corollary 5.2 (`cor:sqrt-sequence`) & Appendix A.7 | `TwoClock.lean` | `sqrtSequenceGraph`, `sqrtSequenceOrder`, `sqrtSequenceGraph_connected_and_isAsymmetric`, `sqrtSequenceGraph_card_verts`, `sqrtSequenceGraph_depth_ge`, `sqrtSequenceGraph_depth_eq_card_sub`, `sqrtSequenceGraph_isBigO`, `sqrtSequenceOrder_isBigO` |
| Section 5, Lemma 5.3 (`lem:join-padding`) & Appendix A.8 | `SlidingGap.lean` | `join_padding_isPseudosimilar`, `join_padding_activeChain`, `join_padding_depth_ge`, `join_padding_connected` |
| Section 5, Theorem 5.4 (`thm:uniform`) & Appendix A.9 | `TwoClock.lean` | `uniform_asymptotic_depth`, `uniform_asymptotic_depth_explicit`, `uniform_asymptotic_depth_nat`, `maxPseudosimilarityDepth_div_tendsto_one` |
| Section 6, Theorem 6.1 (`thm:many-clock`) & Appendix A.10 | `MultiClock.lean` | `multiClockProd`, `multiClockAmbient`, `multiClockRotation`, `multiClockStage`, `manyClockStage_connected_and_isAsymmetric`, `manyClockStage_isPseudosimilar`, `manyClockStage_one_card`, `manyClockStage_one_depth_ge`, `manyClockStage_one_depth_eq_card_sub`, `manyClockStage_chain_stage_connected_and_isAsymmetric` |
| Section 6, Corollary 6.2 (`cor:polylog`) & Appendix A.11 | `Polylog.lean` | `polylogModuli`, `polylogGraph`, `polylogOrder`, `polylogOrder_strictMono`, `polylogOrder_log_log_pos`, `polylogGraph_connected`, `polylogGraph_isAsymmetric`, `polylogGraph_chain_stage_connected_and_isAsymmetric`, `polylogGraph_deficit_le`, `polylogGraph_isBigO`, `polylog_infinite_family` |

## Formalization Notes

- **Author**: Sergey Ivanov
- **Source**: `arXiv:2609.00394v1` (`https://arxiv.org/abs/2609.00394`)

None.

## Source & Attribution

- **Title**: *Graphs with Long Pseudosimilarity Chains under Consecutive Vertex Deletions*
- **Author(s)**: Sergey Ivanov
- **Copyright**: Copyright © 2026 Sergey Ivanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00394 (`arXiv:2609.00394v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
