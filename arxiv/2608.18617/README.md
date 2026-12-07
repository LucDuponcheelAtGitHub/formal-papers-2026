# Hardness of Forcing Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryoma Aoshima, Takashi Horiyama, Atsuki Nagao, Fumiya Sakamoto, Hibiki
Sato, Kazuhisa Seto, and Karin Umebayashi, *Hardness of Forcing Unique Perfect Matchings in
Bipartite Graphs of Maximum Degree 3* (`arXiv:2608.18617`). All 16 compiled results (10 lemmas,
1 corollary, and 5 theorems) and both cited external `NP`-completeness pillars are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Hardness of Forcing Unique Perfect Matchings in Bipartite Graphs of Maximum Degree 3*
- **Author(s)**: Ryoma Aoshima, Takashi Horiyama, Atsuki Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi
- **Copyright**: Copyright © 2026 Ryoma Aoshima, Takashi Horiyama, Atsuki Nagao, Fumiya Sakamoto, Hibiki Sato, Kazuhisa Seto, Karin Umebayashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.18617 (`arXiv:2608.18617v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Layout

General, universe-polymorphic `SimpleGraph` forcing/anti-forcing and 2-subdivision theory lives in
`PaperLib`:

- `PaperLib/Combinatorics/SimpleGraph/MatchingForcing.lean`:
  `PaperLib.SimpleGraph.IsForcingSet`, `PaperLib.SimpleGraph.IsAntiForcingSet`,
  `PaperLib.SimpleGraph.twoSubdivide`, the 2-subdivision perfect-matching bijection, anti-forcing
  middle-edge compression, forcing/anti-forcing duality, bipartiteness equivalence, and maximum
  degree preservation.

Paper-specific definitions, polynomial-time encodings, reductions, and `NP`-completeness theorems
live under `namespace Papers.arxiv_2608_18617` and are re-exported by `Papers/arxiv_2608_18617.lean`:

- `Papers/arxiv_2608_18617/Defs.lean`: encoded problem instances (`ForcingGPMInstance`,
  `ForcingPMInstance`), decision problems (`ForcingGPM`, `ForcingPM`, `AntiForcingGPM`,
  `AntiForcingPM`, and their bipartite bounded-degree restrictions `*BipartiteMaxDeg d`), and
  polynomial-time decision procedures for unique perfect matchings, valid matching inputs, and
  maximum degree bounds.
- `Papers/arxiv_2608_18617/NPMembership.lean`: Lemmas 1–2 (`NP` membership for all four problems
  and their bipartite bounded-degree restrictions).
- `Papers/arxiv_2608_18617/Subdivision.lean`: Lemmas 3–6 and Theorems 1–2 (2-subdivision
  reductions from `ForcingGPM` to `Anti-ForcingGPM` and from `ForcingPM` to `Anti-ForcingPM`,
  preserving bipartiteness and maximum degree at most `k` for `k ≥ 2`).
- `Papers/arxiv_2608_18617/AdamsPillar.lean`: unconditional proof of the Adams–Mahdian–Mahmoodian
  (2004) `NP`-completeness theorem for `ForcingGPM` on bipartite graphs of maximum degree at most
  `3` via a polynomial-time reduction from `Cslib.Complexity.FeedbackVertexSet`.
- `Papers/arxiv_2608_18617/AfshaniGadget.lean`, `Papers/arxiv_2608_18617/AfshaniBlocks.lean`,
  `Papers/arxiv_2608_18617/AfshaniPillar.lean`: unconditional proof of the
  Afshani–Hatami–Mahmoodian (2004) `NP`-completeness theorem for `ForcingPM` on bipartite graphs of
  maximum degree at most `5` via a polynomial-time chain-gadget reduction from
  `ForcingGPMBipartiteMaxDeg 3`.
- `Papers/arxiv_2608_18617/DegreeGadget.lean`: Section 4 vertex-splitting transformation
  `deg5To3Graph` ($5 \to 3$), polynomial-time computability, bipartiteness equivalence, and
  Lemma 7 (`lem_5to3_bipartite`).
- `Papers/arxiv_2608_18617/DegreeReduction.lean`: Theorem 3 (`thm_AFGPM_NPc`), Lemmas 8–10
  (`lem_prop_M_2`, `lem_one_to_one_ch4`, `lem_FPM53_reduction`), Corollary 1 (`cor_forcingset`),
  and Theorems 4–5 (`thm_FPM_NPc`, `thm_AFPM_NPc`).
- `Papers/arxiv_2608_18617/Witnesses.lean`: unconditional non-degenerate joint-hypothesis
  witnesses (`nonvacuity_bipartiteMaxDeg3_problems`, `nonvacuity_section4_split_degree5`).

## Formalized Results

| Paper item | Source locator (`arXiv:2608.18617`) | Lean 4 declaration (`Papers.arxiv_2608_18617`) |
|---|---|---|
| Lemma 1 | `\label{lem:FPM_in_NP}` (`arXiv.tex:150-152`) | `lem_FPM_in_NP` (plus `ForcingGPM_mem_NP`, `*BipartiteMaxDeg_mem_NP`) |
| Lemma 2 | `\label{lem:AFPM_in_NP}` (`arXiv.tex:161-163`) | `lem_AFPM_in_NP` (plus `AntiForcingGPM_mem_NP`, `*BipartiteMaxDeg_mem_NP`) |
| Lemma 3 | `\label{lem:prop_M}` (`arXiv.tex:184-191`) | `lem_prop_M` |
| Lemma 4 | `\label{lem:one-to-one}` (`arXiv.tex:201-203`) | `lem_one_to_one` |
| Lemma 5 | `\label{lem:replace_A}` (`arXiv.tex:259-261`) | `lem_replace_A` |
| Theorem 1 | `\label{thm:FGPMtoAFGPM_reduction}` (`arXiv.tex:287-289`) | `thm_FGPMtoAFGPM_reduction` |
| Theorem 2 | `\label{thm:FPMtoAFPM_reduction}` (`arXiv.tex:322-324`) | `thm_FPMtoAFPM_reduction` |
| Lemma 6 | `\label{lem:bipartite}` (`arXiv.tex:346-349`) | `lem_bipartite`, `lem_bipartite_exact` |
| Theorem 3 | `\label{AFGPM_NPc}` (`arXiv.tex:364-366`) | `thm_AFGPM_NPc` |
| Lemma 7 | `\label{lem:5to3_bipartite}` (`arXiv.tex:406-408`) | `lem_5to3_bipartite` |
| Lemma 8 | `\label{lem:prop_M_2}` (`arXiv.tex:423-427`) | `lem_prop_M_2` |
| Lemma 9 | `\label{lem:one_to_one_ch4}` (`arXiv.tex:453-455`) | `lem_one_to_one_ch4` |
| Corollary 1 | `\label{cor:forcingset}` (`arXiv.tex:485-489`) | `cor_forcingset` |
| Lemma 10 | `\label{FPM53_reduction}` (`arXiv.tex:496-498`) | `lem_FPM53_reduction` |
| Theorem 4 | `\label{FPM_NPc}` (`arXiv.tex:530-532`) | `thm_FPM_NPc` |
| Theorem 5 | `\label{AFPM_NPc}` (`arXiv.tex:542-544`) | `thm_AFPM_NPc` |
| Adams et al. (2004) | Cited at `arXiv.tex:370` | `ForcingGPMBipartiteMaxDeg_three_npComplete` |
| Afshani et al. (2004) | Cited at `arXiv.tex:536` | `ForcingPMBipartiteMaxDeg_five_npComplete` |

## Formalization Notes

- Every compiled lemma, corollary, and theorem in `arXiv:2608.18617` holds as stated and is
  formalized faithfully without weakening hypotheses or conclusions.
- Both external `NP`-completeness results cited in the paper — Adams, Mahdian, and Mahmoodian
  (2004) for `ForcingGPM` on bipartite graphs of maximum degree at most `3` (`arXiv.tex:370`), and
  Afshani, Hatami, and Mahmoodian (2004) for `ForcingPM` on bipartite graphs of maximum degree at
  most `5` (`arXiv.tex:536`) — are proved unconditionally under standard Lean axioms by explicit
  polynomial-time reductions from `Cslib.Complexity.FeedbackVertexSet_npComplete`, avoiding any
  extra axiomatic assumptions.
