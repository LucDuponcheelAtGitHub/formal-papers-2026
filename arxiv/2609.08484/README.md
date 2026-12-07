# Sequence b-Colorings in Graphs (`arXiv:2609.08484`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sequence b-colorings in graphs*
- **Author(s)**: Marko Jakovac, Michael S. Lang
- **Copyright**: Copyright © 2026 Marko Jakovac, Michael S. Lang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08484 (`arXiv:2609.08484v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes Marko Jakovac and Michael S. Lang, *"Sequence b-colorings in graphs"* (`arXiv:2609.08484`, compiled source `s-b-colorings-final.tex`) in Lean 4 inside `namespace Papers.arxiv_2609_08484`, exported via `Papers/arxiv_2609_08484.lean`.

All theorems and proofs are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including an unconditional polynomial-time Karp reduction chain proving $\mathrm{NP}$-completeness of `B-CHROMATIC NUMBER` and `SEQUENCE-B-COLORING` directly from `threeSATLanguage`. Two localized source discrepancies (the $K_5 \square K_2$ example in Section 2 and connectedness for $1$-term sequences $(s_1)$ with $s_1 \ge 2$ in Section 3) are refuted and sharply repaired under standard Lean axioms as detailed in [Formalization Notes](#formalization-notes). Open Conjecture 5.5 (`regularGirth6Conjecture`) is formalized as a `Prop` definition in `RegularGirth8.lean`, alongside the concluding remarks in Section 7 (`seqBChromaticNumber_eq_add_one_of_realizesFinSeq` in `RegularGirth67.lean`; Questions 2–4 are open research problems).

## Module Map

- [`Papers/arxiv_2609_08484.lean`](Papers/arxiv_2609_08484/): Top-level export importing all modules below.
- [`Defs.lean`](Papers/arxiv_2609_08484/Defs.lean): Sequence predicates (`IsValidFinSeq`, `IsValidInfSeq`, `prefixSeq`, `constSeq`, `constFinSeq`, `consSeq`, `appendOneSeq`, `finSeqAppendOne`, `finSeqIncLast`, `finSeq2`, `finSeq3`, `oneAddFinSeq`, `regularGoalSeq`), CDVs and b-colorings (`IsCDV`, `IsBColoring`, `bChromaticNumber`), realization and spectra (`cdvCount`, `ColoringRealizes`, `RealizesFinSeq`, `IsMaximalRealization`, `IsMinimalNonRealization`, `RealizesInfSeq`, `seqSpectrum`, `seqChromaticNumber`, `seqBChromaticNumber`), sequential $m$-degree (`numDegGe`, `seqMDegree`), and isomorphism invariance.
- [`Basic.lean`](Papers/arxiv_2609_08484/Basic.lean): Greedy completion (`exists_coloring_extend_of_degree_le`), classical $\chi/\varphi$ identities and $K_n$ characterization (`realizesFinSeq_completeGraph_iff`), Proposition 2.4 (`seq_bColoring_ineqs`), Remark 2.5 (`sum_le_numDegGe_of_realizesFinSeq`), Proposition 2.7 ($m_S$-degree bound, `seqBChromaticNumber_le_seqMDegree`), Section 2 examples ($C_4$ and the connected $K_5 \square K_2$ counterexample refuting $\varphi_{(3^\infty)}(K_5 \square K_2) = 2$), and Section 3 realizability (Lemma 3.1, Theorem 3.2) with the connected disproof and sharp connected repair (`exists_connected_graph_realizesFinSeq_repair`, `exists_connected_graph_realizesInfSeq`).
- [`ComplexityBChromatic.lean`](Papers/arxiv_2609_08484/ComplexityBChromatic.lean): $\mathrm{NP}$-membership (`bChromaticLanguage_inNP`) and unconditional $\mathrm{NP}$-completeness (`bChromaticLanguage_isNPComplete`, Irving–Manlove 1999 Theorem 8) via a polynomial-time Karp reduction from `threeSATLanguage`.
- [`ComplexitySequence.lean`](Papers/arxiv_2609_08484/ComplexitySequence.lean): `SEQUENCE-B-COLORING` for eventually-$1$ sequences (`sequenceBColoringLanguage`, `seqExtendGraph`), $\mathrm{NP}$-membership (`sequenceBColoringLanguage_inNP`), and Theorem 3.3 $\mathrm{NP}$-completeness (`sequenceBColoringLanguage_isNPComplete`, `fixedSeqBColoringLanguage_isNPComplete`).
- [`CyclesBasic.lean`](Papers/arxiv_2609_08484/CyclesBasic.lean): Chromatic and b-chromatic properties of cycles, two-color cycle characterizations (`realizes_rr_cycleGraph_even`, `not_realizes_r_add_one_cycleGraph_even`), three-color bounds (Lemma 4.1, Corollary 4.2, Lemma 4.3, Corollary 4.4), and explicit constructions (Lemma 4.5, Lemma 4.6).
- [`CyclesMod12.lean`](Papers/arxiv_2609_08484/CyclesMod12.lean): Complete classification of three-term sequences on cycles (`C_3`, `C_4`, and modulo-12 tables `cycleRealizedMaxList` / `cycleForbiddenMinList` for $n \ge 5$, Proposition 4.7) and extremal corollaries (Corollaries 4.8 and 4.9, `cycleGraph_max_t11`, `cycleGraph_max_ttt`).
- [`Heawood.lean`](Papers/arxiv_2609_08484/Heawood.lean): `heawoodZMod14`, `heawoodSubset` (Figure 1), explicit isomorphism to `Configuration.leviGraph (ZMod 7) Configuration.FanoCyclicLine`, regularity/bipartiteness/girth/diameter/vertex-transitivity, and Proposition 5.2 (`not_realizesFinSeq_leviGraph_3111`).
- [`RegularGirth67.lean`](Papers/arxiv_2609_08484/RegularGirth67.lean): Two-step neighborhood toolkit, Theorem 5.1 (`realizes_oneAddFinSeq_of_isRegularOfDegree_of_girth_ge_six`), Kouider's theorem (`kouider_bChromaticNumber_of_girth`), and $\varphi_S(G) = d + 1$ (`seqBChromaticNumber_eq_add_one_of_realizesFinSeq`).
- [`RegularGirth8.lean`](Papers/arxiv_2609_08484/RegularGirth8.lean): Theorem 5.3 (`(2^{d+1})`), Theorem 5.4 (`(2, 2, 2, 2)`), Conjecture 5.5 (`regularGirth6Conjecture`), and Theorem 5.6 (`(d^d, 1)`).
- [`ChiThreeCases.lean`](Papers/arxiv_2609_08484/ChiThreeCases.lean): Recoloring helpers and Case 2 ($P_3$, `chi3_case_p3`) of Theorem 6.1.
- [`ChiThreeComplCases.lean`](Papers/arxiv_2609_08484/ChiThreeComplCases.lean): Case 3 ($\overline{P_3}$, `chi3_case_p3_compl`) and Case 4 ($\overline{K_3}$, `chi3_case_k3_compl`) of Theorem 6.1.
- [`CliqueObstruction.lean`](Papers/arxiv_2609_08484/CliqueObstruction.lean): Proposition 6.2 (`not_realizes_twoOneInf_of_clique_degree_lt`) and the $6$-vertex counterexample to its converse (`cliqueCounterexample`).
- [`ChiThree.lean`](Papers/arxiv_2609_08484/ChiThree.lean): Section 6 small graphs (`K_1`, `K_2`), connected bipartite graphs (`realizesFinSeq2_twoOne_of_connected_of_isBipartite`), the forbidden families $T_{r,s,t}$ (`triangleWithLeaves`) and $C_5$, Case 1 ($K_3$, `chi3_case_k3`), and complete Theorem 6.1 (`realizes_twoOneInf_iff_of_connected_of_chromaticNumber_eq_three`).

## Formalization Notes

Recorded discrepancies against the compiled source `s-b-colorings-final.tex` (`arXiv:2609.08484`), all verified and formalized under standard Lean axioms in `Papers.arxiv_2609_08484`.

### 1. Section 2 Example: $\varphi_{(3^\infty)}(K_5 \square K_2)$ (`s-b-colorings-final.tex:168`)

- **Source statement**: For $G = K_5 \square K_2$ and $S = (3^\infty)$, Section 2 (`s-b-colorings-final.tex:168`, `arXiv:2609.08484`) writes $\varphi_S(G) = 2$, $m_S(G) = 3$, and $\varphi(G) = 5$.
- **Discrepancy**: The graph $K_5 \square K_2$ is indeed finite, simple, and connected (`Papers.arxiv_2609_08484.connected_k5BoxK2`) with $m_{(3^\infty)}(K_5 \square K_2) = 3$ (`Papers.arxiv_2609_08484.seqMDegree_k5BoxK2_constThree`) and classical b-chromatic number $\varphi(K_5 \square K_2) = 5$ (`Papers.arxiv_2609_08484.bChromaticNumber_k5BoxK2`). However, $K_5 \square K_2$ does not realize any prefix $(3^k)$ for $k \ge 1$:
  - for $1 \le k \le 4$, no proper $k$-coloring exists since $K_5 \subseteq K_5 \square K_2$ forces $\chi(K_5 \square K_2) = 5 > k$;
  - for $k \ge 5$, Remark 2.5 requires $\sum_{i=1}^k 3 = 3k \le n_k(K_5 \square K_2) \le |V(K_5 \square K_2)| = 10$, which is impossible since $3k \ge 15 > 10$.
  Hence the $(3^\infty)$-spectrum of $K_5 \square K_2$ is empty (`Papers.arxiv_2609_08484.not_realizesInfSeq_k5BoxK2_constThree`), and $\varphi_{(3^\infty)}(K_5 \square K_2) \ne 2$ (`Papers.arxiv_2609_08484.seqBChromaticNumber_k5BoxK2_constThree_eq_zero`, `Papers.arxiv_2609_08484.seqBChromaticNumber_k5BoxK2_constThree_ne_two`).
- **Companion example**: The second example in the same paragraph ($G = C_4$, $S = (2, 1^\infty)$, $\varphi_S(C_4) = \varphi(C_4) = 2 < 3 = m_S(C_4)$) holds as stated and is proved in `Papers.arxiv_2609_08484.seqBChromaticNumber_cycleGraph_four` and `Papers.arxiv_2609_08484.seqMDegree_cycleGraph_four`.

### 2. Section 3 Realizability Under the Standing Connectedness Convention (Lemma 3.1 and Theorem 3.2, `s-b-colorings-final.tex:185–220`)

- **Source statement**: Section 2 (`s-b-colorings-final.tex:87`) states the standing convention *"We consider only finite simple connected graphs."* Under this convention, Lemma 3.1 (2) states that if $(s_1, \ldots, s_k)$ is realizable then $(s_1, \ldots, s_{k-1}, s_k + 1)$ is realizable, and Theorem 3.2 states that every finite sequence is realizable by applying this operation starting from $K_1$ for $k = 1$.
- **Discrepancy**: For $k = 1$, any proper $1$-coloring forbids all edges, so a connected graph admitting a $1$-coloring has at most one vertex and therefore at most one color-dominating vertex. Consequently, no finite connected simple graph realizes any $1$-term sequence $(s_1)$ with $s_1 \ge 2$ (`Papers.arxiv_2609_08484.not_realizesFinSeq_one_ge_two_of_connected`), and the vertex-addition step of Lemma 3.1 (2) at $k = 1$ produces an isolated vertex, disconnecting the graph.
- **Formalization & Sharp Repair**: Both interpretations are formalized in `Papers/arxiv_2609_08484/Basic.lean` under standard Lean axioms:
  - For general finite simple graphs (dropping connectedness), Lemma 3.1 (`Papers.arxiv_2609_08484.satIter_append_one`, `Papers.arxiv_2609_08484.satIter_succ_last`) and Theorem 3.2 (`Papers.arxiv_2609_08484.exists_graph_realizesFinSeq`, `Papers.arxiv_2609_08484.exists_graph_realizesInfSeq`) hold in full.
  - Under connectedness, `Papers.arxiv_2609_08484.not_realizesFinSeq_one_ge_two_of_connected` refutes the $k = 1$, $s_1 \ge 2$ case (with connected graphs like $K_1$ and $K_{s_1, 1}$ providing non-vacuous connected witnesses), while `Papers.arxiv_2609_08484.exists_connected_graph_realizesFinSeq_repair` establishes the sharp connected theorem for all finite sequences satisfying $k = 1 \implies s_1 = 1$, and `Papers.arxiv_2609_08484.exists_connected_graph_realizesInfSeq` establishes connected realizability for every valid infinite sequence.
