# On the Realizability of Edge-Girth Sequences (`arXiv:2607.25629v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Realizability of Edge-Girth Sequences* by Lilian Marey, Paul
Hilaire, and Charlotte Laclau (`arXiv:2607.25629v3`).

## Source & Attribution

- **Title**: *On the Realizability of Edge-Girth Sequences*
- **Author(s)**: Lilian Marey, Paul Hilaire, Charlotte Laclau
- **Copyright**: Copyright © 2026 Lilian Marey, Paul Hilaire, Charlotte Laclau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25629v3 (`arXiv:2607.25629v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, propositions, theorems, remarks, and concrete figure
realizations in `Papers/arxiv_2607_25629/` live inside `namespace Papers.arxiv_2607_25629` and
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorems or conditional hypotheses.

All 13 lemmas, propositions, and theorems of `arXiv:2607.25629v3`—culminating in the recursive
characterization of realizable edge-girth sequences (Theorem 6.1, `thm:c5:main`)—together with the
concrete graph realizations in Figure 1 (`fig:c5:edge-girth-seq`) and Figure 6
(`fig:c5:same-seq-diff-vertices`), are formalized and proved. In addition, `Examples.lean` includes
a supplementary verified example based on the 9-vertex Petersen-minus-vertex-and-edge graph
(`petersenMinusGraph`), proving constructively that $d^*_{(5^{(11)})} = 4$,
$d^*_{(5^{(11)}, 11^{(8)})} \ge 7$, $(5^{(11)}, 11^{(12)})$ is finitely realizable via two path
attachments (Proposition 3.6, `prop:c5:add-path`), and the exact multiplicity thresholds are
$\underline{m}_{(5^{(11)})}^{(11)} = 7$ and $\overline{m}_{(5^{(11)})}^{(11)} = 12$. This
supplementary verified example is not part of `arXiv:2607.25629v3` (it serves as an additional
concrete illustration of Equation (2) and Theorem 6.1). The open questions discussed in Section 7
(`sec:c5:conclusion`, apart from the concrete realizations in Figure 6,
`fig:c5:same-seq-diff-vertices`) are outside the theorem statements of the paper.

## Module Structure

- `Papers/arxiv_2607_25629.lean`: Umbrella export module.
- `Papers/arxiv_2607_25629/Defs.lean`: Preliminaries (Section 2, `sec:c5:notation`) — `edgeGirth`
  (Definition 2.1, `def:c5:edge-girth`), `edgeGirthSeq` (Definition 2.2, `def:c5:edge-girth-seq`) on
  `SimpleGraph V` valued in `Multiset ℕ∞`, `IsAdmissible`, `IsFiniteAdmissible`, `Realizable`,
  `FiniteRealizable` (Definition 2.4, `def:c5:realizable`), `maxSeq` (Definition 2.3,
  `def:c5:seq-C`), `maxDiam` (Definition 2.7, `def:c5:diam`; Remark 2.8,
  `rem:c5:diam-welldefined`), closed-walk characterization (Lemma 2.9, `lem:c5:closed-walk`),
  realizing-cycle shortest-path distances (Proposition 2.10, `prop:c5:realizing-shortest`), and the
  edge-overlap bound for two $g$-cycles (Proposition 2.11, `prop:c5:overlap`).
- `Papers/arxiv_2607_25629/Operations.lean`: Vertex identification `identifyGraph`
  (Definition 3.1, `def:c5:vertex-id`), additivity of edge-girth sequences, closure of `Realizable`
  and `FiniteRealizable` under multiset sum, and exact distance formulas (Proposition 3.2,
  `prop:c5:concat`).
- `Papers/arxiv_2607_25629/EdgeRemoval.lean`: Edge removal (Definition 3.3, `def:c5:edge-removal`),
  preservation of edge-girths outside removed sets (Proposition 3.4, `prop:c5:remove-girth`),
  connected-component decomposition, and chain/component rejoining (`rejoinChain`, `rejoinGraph`).
- `Papers/arxiv_2607_25629/PathAttachment.lean`: Path attachment `attachPath`
  (Definition 3.5, `def:c5:path-attachment`), edge-girth sequence formula (Proposition 3.6,
  `prop:c5:add-path`), and exact distance formulas (`attachPath_dist_inr_inl`,
  `attachPath_dist_inl_eq`).
- `Papers/arxiv_2607_25629/BaseCases.lean`: Base cases (Section 4, `sec:c5:base`) — `pathGraph`
  realization of $(\infty^{(m)})$ (Remark 4.1), unique finite–infinite decomposition
  (Proposition 4.2, `prop:c5:decomposition`), `cycleGraph` edge-girth sequence, and exact
  realizability criterion for constant sequences (Proposition 4.3, `prop:c5:constant`).
- `Papers/arxiv_2607_25629/Chaining.lean`: Appendable multiplicity sets `appendableMult`,
  `appendableMultLt`, `appendableMultGt` (Definition 5.1, `def:c5:D`), inductive reduction
  (Proposition 5.2, `prop:c5:induction`), and the Chaining Lemma (Lemma 5.4, `lem:c5:chain`).
- `Papers/arxiv_2607_25629/MainTheorem.lean`: Known appendable multiplicities (Remark 5.3,
  `rem:c5:D-known`), multiplicity thresholds `lowerMult` and `upperMult` (Equation (2),
  `eq:c5:mbar`), characterizations of $\mathcal{D}_{S,<}^{(g)}$ (Proposition 5.5,
  `prop:c5:d-low-diam`) and $\mathcal{D}_{S,>}^{(g)}$ (Proposition 5.6, `prop:c5:d-high-diam`),
  and the complete recursive characterization of realizable edge-girth sequences (Theorem 6.1,
  `thm:c5:main`: `realizable_constant_nat_iff`, `realizable_replicate_admissible_iff`,
  `realizable_add_replicate_top_iff`, `realizable_add_replicate_nat_iff`,
  `realizable_intermediate_of_mem_Icc`, `realizable_iff_characterization`, `realizable_iff`).
- `Papers/arxiv_2607_25629/Examples.lean`: Concrete realizations from Figure 1
  (`fig:c5:edge-girth-seq`) and Figure 6 (`fig:c5:same-seq-diff-vertices`), together with a
  supplementary verified example based on the 9-vertex Petersen-minus-vertex-and-edge graph
  (`petersenMinusGraph`, `maxDiam_replicate_eleven_five`, `remV1Step1Graph`,
  `remV1CounterexampleGraph`, `finiteRealizable_five_11_eleven_12`,
  `lowerMult_replicate_eleven_five`, `upperMult_replicate_eleven_five`).
