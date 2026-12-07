# Counterexamples to Two Conjectures on Modular Edge Colorings of Graphs (`arXiv:2608.10687`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms of *Counterexamples to two conjectures on modular edge colorings of graphs* (`arXiv:2608.10687`, math.CO, 2026) by Chunqiang Guo and Baoyindureng Wu.

## Scope

- **Scope**: Formalizes all main conjectures, definitions, lemmas, Theorem 1.3, bipartite and nonbipartite counterexample constructions (Sections 1–4), and Corollary 1.4 from `Counterexamples.tex`.

## Source & Attribution

- **Title**: *Counterexamples to two conjectures on modular edge colorings of graphs*
- **Author(s)**: Chunqiang Guo, Baoyindureng Wu
- **Copyright**: Copyright © 2026 Chunqiang Guo, Baoyindureng Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10687 (`arXiv:2608.10687v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Source Section / Result | Lean Declarations | Module |
| --- | --- | --- |
| Conjectures 1.1 & 1.2 | `BotlerColucciKohayakawaConjecture`, `BertheEtAlConjecture`, `botlerColucciKohayakawaConjecture_iff_forall_finite`, `bertheEtAlConjecture_iff_forall_finite` | `Papers.arxiv_2608_10687.Defs` |
| Section 3 parameters & Section 4 graph constructions | `theta`, `tSeq`, `gFun`, `IsInBipartiteFamily`, `blockBipartiteGraph`, `blockX`, `blockY`, `edgeSwitchGraph` | `Papers.arxiv_2608_10687.Defs` |
| Section 2 color-degree lemma (`lem:k-colors-at-vertex`) | `colorDegree_eq_of_lt_two_mul`, `degree_labelGraph_eq_one_of_degree_eq`, `existsUnique_heavyColor_of_degree_eq_two_mul`, `heavyColor` | `Papers.arxiv_2608_10687.LowerBound` |
| Section 3 general lower bound (`lem:general-lower-bound`, `eq:general-bound`) & `e(G[X]) = e(G[Y])` | `general_lower_bound`, `card_edgeFinset_induce_eq` | `Papers.arxiv_2608_10687.LowerBound` |
| Section 3 optimal parameter & Theorem 1.3 (`lem:choice-t`, `thm1`) | `tSeq_bounds`, `gFun_le_gFun_tSeq`, `tendsto_tSeq_div`, `tendsto_gFun_tSeq_div`, `lower_bound_asymptotic` | `Papers.arxiv_2608_10687.LowerBound` |
| Section 4.1 bipartite counterexamples (`fig:block-family`) | `blockBipartiteGraph_isInBipartiteFamily`, `IsInBipartiteFamily.{adj_of_mem_heavy,connected,isBipartite,isZeroModGraph,degree_mem,card_edgeFinset_induce_X}` | `Papers.arxiv_2608_10687.Examples` |
| Section 4.2 nonbipartite counterexamples (`fig:edge-change`) | `exists_edgeSwitch_params`, `edgeSwitchGraph_degree_eq`, `card_edgeFinset_induce_edgeSwitchGraph_{X,Y}`, `edgeSwitchGraph_not_isBipartite`, `edgeSwitchGraph_connected`, `edgeSwitchGraph_isZeroModGraph` | `Papers.arxiv_2608_10687.Examples` |
| Corollary 1.4 (`cor:counterexamples`) | `counterexamples_bipartite_lower_bound`, `counterexamples_nonbipartite_lower_bound`, `not_{botlerColucciKohayakawa,bertheEtAl}Conjecture_by_{bipartite,nonbipartite}`, `counterexamples_disprove_conjectures` | `Papers.arxiv_2608_10687.Examples` |
| Small-parameter checks (`k = 2`) | `blockBipartiteGraph_two_one_sanity`, `nonbipartite_two_sanity` | `Papers.arxiv_2608_10687.Examples` |

All paper declarations live inside `namespace Papers.arxiv_2608_10687`, built atop the canonical modular edge-coloring and `$0_k$-graph` carriers in `PaperLib.Combinatorics.EdgeColoring.ModularColoring` and `PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring`.
