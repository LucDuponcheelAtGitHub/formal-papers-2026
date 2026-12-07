# Upper bounds on the running time of bootstrap percolation (`arXiv:2604.22630v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Weichan Liu, Xiangxiang Nie, Simón Piga, and Bjarne Schülke,
*Upper bounds on the running time of bootstrap percolation* (`arXiv:2604.22630v1`).

## Canonical Carriers

Canonical shared carriers and background theorems are imported from `Mathlib`, `TauCeti`, and
`PaperLib`:

- `TauCeti.UniformHypergraph` and its single-forbidden Turán number/density and supersaturation
  theorem (`PaperLib.Combinatorics.Hypergraph.Supersaturation`).
- Uniform hypergraph bootstrap percolation, its `2`-uniform bridge to `SimpleGraph` bootstrap
  percolation (`PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.Basic`), and the
  edge-addition step index and single-edge deletion bridge
  (`PaperLib.Combinatorics.Hypergraph.BootstrapPercolation.StepIndex`).
- The Erdős–Stone–Simonovits theorem, `SimpleGraph`–`UniformHypergraph` Turán bridge, and
  partiteness of two-edge hypergraphs
  (`PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStoneSimonovits`).

## Formalization Notes

- **Theorem 1.2 (`main.tex:673-678`, `arXiv:2604.22630v1`)**:
  the primary theorem `Papers.arxiv_2604_22630.maxBootstrapTime_graph_le_chromaticNumber_add_eps`
  includes the nonzero-denominator condition `2 ≤ (F.deleteEdges {e}).chromaticNumber` so that
  `χ(F - e) - 1` is nonzero; the complementary single-edge case
  `(F.deleteEdges {e}).chromaticNumber ≤ 1` is formalized in
  `Papers.arxiv_2604_22630.maxBootstrapTime_graph_le_one_of_deleteEdges_eq_bot` (`M_F(n) ≤ 1`) and
  `Papers.arxiv_2604_22630.maxBootstrapTime_graph_le_eps_of_chromaticNumber_le_one`
  (`M_F(n) ≤ ε * n.choose 2` for large `n`).
- **Claim 3.2 (`main.tex:806-825`, `arXiv:2604.22630v1`)**:
  in the direct proof of Theorem 3.1 (`main.tex:738-767`), in Claim 3.2 (`main.tex:806-808`), and
  in the Type 2–4 copy-counting bounds (`main.tex:828-862`), the intermediate unlabelled copy count
  over `k + 1` fixed vertices carries an `F`-dependent multiplicity factor, whereas `main.tex:820`
  writes `|ℱ_1^j| ≤ n^{v(F) - (k + 1)}` and `main.tex:807` writes `|ℱ_1| ≤ n^{v(F) - 1}`. In
  `Papers.arxiv_2604_22630.exists_stepFiber_typeOne_gt_pow`, we exhibit a `7`-vertex, `4`-step
  `K_4^{(3)}` bootstrap process (`k = 3`, `v(F) = 4`) where `#ℱ_1^4 ≥ 2 > 1 = 7^{4 - (3 + 1)}`,
  showing that the per-fiber bound at `main.tex:820` requires the `F`-dependent multiplicity factor.
  In `Papers.arxiv_2604_22630.card_typeOneCopies_le`, we prove the repaired bound
  `#ℱ_1 ≤ (Fintype.card U).descFactorial (k + 1) * (Fintype.card V) ^ (Fintype.card U - 1)`,
  which is absorbed into the constant hierarchy in the proof of Theorem 1.3 (`main.tex:864-866`).
  We also prove that the exact constant-`1` bound `≤ n^{v(F) - 1}` holds for distinct vertex sets
  (`Papers.arxiv_2604_22630.card_vertexSets_typeOneCopies_le`), three-edge hypergraphs
  (`Papers.arxiv_2604_22630.card_typeOneCopies_le_of_card_edges_eq_three`), and `(k + 1)`-vertex
  hypergraphs (`Papers.arxiv_2604_22630.card_typeOneCopies_le_of_card_eq_add_one`).

## Module Structure

- `Papers/arxiv_2604_22630.lean`: umbrella re-exporting all paper modules.
- `Papers/arxiv_2604_22630/CopyCounting.lean`: elementary binomial bounds, the one-edge bound
  `M_F(n) ≤ 1`, embedding extraction from unlabelled copies, pinned-vertex copy and vertex-set
  counting, and step-edge extraction `stepGraph`.
- `Papers/arxiv_2604_22630/SimpleBound.lean`: the Fabian–Morris–Szabó bound (Proposition 1.6 of
  [FMS:2508], cited in Section 1: `M_F(n) ≤ 2 * ex(n, F)`) for hypergraphs and simple graphs, and
  the direct proof of Theorem 3.1.
- `Papers/arxiv_2604_22630/MainTheorem.lean`: step indices `i(D)`, `j(D)`, completion edge `e_D`,
  the four-type partition `ℱ_1, ℱ_2, ℱ_3, ℱ_4`, Claim 3.2 and its exact constant-`1` companions,
  Claim 3.3, and the main hypergraph theorem Theorem 1.3.
- `Papers/arxiv_2604_22630/GraphCorollaries.lean`: Theorem 1.2, one-edge companion bounds,
  Theorem 1.1, concrete non-vacuity witnesses (`K_5`, `K_4`, `K_4^{(3)}`), and the `K_4^{(3)}`
  step-fiber sharpness witness.

## Main Result Correspondence

| Paper result (`main.tex`) | Lean declaration |
| :--- | :--- |
| Theorem 1.1 (L664–666) | `Papers.arxiv_2604_22630.maxBootstrapTime_completeGraph_le` |
| Theorem 1.2 (L673–678) | `Papers.arxiv_2604_22630.maxBootstrapTime_graph_le_chromaticNumber_add_eps` |
| Fabian–Morris–Szabó bound (Proposition 1.6 of [FMS:2508], cited in Section 1, L683–686) | `Papers.arxiv_2604_22630.maxBootstrapTime_le_two_mul_extremalNumber` |
| Theorem 1.3 (L704–711) | `Papers.arxiv_2604_22630.maxBootstrapTime_le_turanDensity_eraseEdge_add_eps` |
| Theorem 2.1 (Supersaturation, L732–734) | `TauCeti.UniformHypergraph.exists_supersaturation_single` |
| Theorem 3.1 (L738–740) | `Papers.arxiv_2604_22630.maxBootstrapTime_le_turanDensity_add_eps` |
| Claim 3.2 (L806–808) | `Papers.arxiv_2604_22630.card_typeOneCopies_le`, `card_vertexSets_typeOneCopies_le`, `card_typeOneCopies_le_of_card_edges_eq_three`, `card_typeOneCopies_le_of_card_eq_add_one` |
| Claim 3.3 (L838–840) | `Papers.arxiv_2604_22630.disjoint_completionEdges_typeTwo`, `disjoint_completionEdges_typeThree`, `disjoint_completionEdges_typeFour` |

## Source & Attribution

- **Title**: *Upper bounds on the running time of bootstrap percolation*
- **Author(s)**: Weichan Liu, Xiangxiang Nie, Simón Piga, Bjarne Schülke
- **Copyright**: Copyright © 2026 Weichan Liu, Xiangxiang Nie, Simón Piga, Bjarne Schülke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22630 (`arXiv:2604.22630v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
