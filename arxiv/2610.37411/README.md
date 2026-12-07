# Measuring Sudoku Difficulty: Formulation, Propagation and Uniqueness Certification

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in Aled Williams, *"Measuring Sudoku Difficulty:
Formulation, Propagation and Uniqueness Certification"* (`arXiv:2610.37411`).

## Formalization Notes

- **Title**: *Measuring Sudoku Difficulty: Formulation, Propagation and Uniqueness Certification*
- **Author**: Aled Williams
- **Source**: `arXiv:2610.37411v1` (https://arxiv.org/abs/2610.37411)

None.

## Source & Attribution

- **Title**: *Measuring Sudoku Difficulty: Formulation, Propagation and Uniqueness Certification*
- **Author(s)**: Aled Williams
- **Copyright**: Copyright © 2026 Aled Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37411 (`arXiv:2610.37411`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, integer and linear programming formulations, propositions, lemmas,
corollaries, and analytical appendix results in `arXiv:2610.37411` are formalized inside
`namespace Papers.arxiv_2610_37411` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional hypotheses. Empirical
instance generation, commercial MILP solver runtime experiments, and statistical regression /
prediction benchmarks in Sections 6–8 are computational experiments rather than mathematical
theorems and lie outside formalization scope (while the mathematical zero-clipping error
monotonicity property in Section 6.2 and Appendix B.5 and the coloured incidence-graph symmetry
canonicalisation in Section 6.1 and Appendix B.1 are formalized in full).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_37411/SudokuDefs.lean` | `9 × 9` grids and partial puzzles via `Matrix.IsSudokuMatrixFinSq`, clue operations (`addClue`, `deleteClues`, `cellDiffSet`), unit-sharing (`810` peer pairs, `324` row pairs), `SudokuSymmetry` group action, and `canonicalGrid`. |
| `Papers/arxiv_2610_37411/AssignmentModel.lean` | Binary assignment MILP and LP relaxation (`729` variables, `324` Sudoku equalities), exclusion cut (`prop_exclude`), alternative-solution objective `-81 + 2m`, four-cell difference bound via bipartite cycle parity (`prop_four`), and strengthened `≤ 77` cut. |
| `Papers/arxiv_2610_37411/NaturalFormulation.lean` | Integer-cell big-`M` natural completion formulation, cell-witness exclusion, row-order and full-order uniqueness exclusions (`prop_order`), complete LP relaxation characterization on the clue-consistent box (`prop_box` and Appendix A.1), and unit-sum (`45`) and row-rank tightenings. |
| `Papers/arxiv_2610_37411/DeletionMargin.lean` | Deletion margin `ρ(P)` MILP equivalence and uniqueness characterization (`prop_deletion_margin`), minimal unavoidable set hitting-number duality (`prop_margin`), clue-addition bound (`cor_rho`), non-minimal puzzle witness with `ρ(P) = 1`, and Appendix A.3 relabeling non-invariance of `ℓ₁` digit distance. |
| `Papers/arxiv_2610_37411/SinglesPropagation.lean` | Generalized `n^2 × n^2` Sudoku and assignment LP relaxation, naked and hidden singles steps, Provan's singles exactness theorem (`prop_singles_gen`, `lem_singles`), `n ^ 4` step bound, and deterministic synchronous singles closure (Appendix B.4 and Section 7.7). |
| `Papers/arxiv_2610_37411/ClueFeatures.lean` | Row, column, block, and digit clue-count vectors, variance and Shannon entropy nonnegativity, exact imbalance extrema `imbalanceMax` and `imbalanceMin` (Appendix A.2), normalized imbalance indices in `[0, 1]` with degenerate characterization (`C = 80` on `17 ≤ C ≤ 80`), direct-elimination candidate mass and log-ambiguity, and `max 0` clipping MAE/MSE bounds (Section 6.2 and Appendix B.5). |
| `Papers/arxiv_2610_37411/IncidenceSymmetry.lean` | `117`-vertex coloured puzzle incidence graph (`243 + C` edges), `K_{9,9}` line-intersection graph automorphism dichotomy, and equivalence between colour-preserving incidence-graph isomorphisms and `SudokuSymmetry` transformations (`4`-colour unconditionally, `3`-colour under row-clue consistency; Appendix B.1). |
| `Papers/arxiv_2610_37411/ResidualGraph.lean` | Candidate-count and forced-cell summary features, solved blank proportion, the residual peer graph on cells unresolved after singles closure, its six graph summary statistics, and non-vacuity witnesses separating hidden from naked singles and inhabiting a nonempty residual graph. |
| `Papers/arxiv_2610_37411/SymmetryAndInvariance.lean` | Full `SudokuSymmetry` invariance/equivariance across clue features, direct candidates, singles propagation, residual-graph summaries, and the assignment MILP/LP formulation, together with concrete witnesses showing raw natural LP/ordering non-invariance under digit relabeling while preserving integer solution sets (Section 7.5). |
| `Papers/arxiv_2610_37411.lean` | Top-level umbrella module exporting all modules of `Papers.arxiv_2610_37411`. |
