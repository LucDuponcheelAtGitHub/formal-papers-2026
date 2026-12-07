# Unique Winning Opening Move in Three-Row Chomp

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Erez Sheiner, *"Unique Winning Opening Move in Three-Row Chomp"* (`arXiv:2605.23837`).

## Formalization Notes

None.

All definitions, lemmas, recurrence formulas, propositions, and proofs in Erez Sheiner, *"Unique Winning Opening Move in Three-Row Chomp"* (`arXiv:2605.23837`) hold as stated and are formalized directly under standard Lean axioms.

## Source & Attribution

- **Title**: *Unique Winning Opening Move in Three-Row Chomp*
- **Author(s)**: Erez Sheiner
- **Copyright**: Copyright © 2026 Erez Sheiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23837 (`arXiv:2605.23837v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete formalization of `arXiv:2605.23837` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero unproved assumptions or omitted results.

In 1974, David Gale introduced the game of Chomp and asked whether winning opening moves from rectangular boards are unique, reporting uniqueness on `3 × n` rectangles for `n ≤ 100`. While uniqueness fails in general for larger numbers of rows, Sheiner proves that every `3 × n` Chomp rectangle (`n ≥ 1`) admits **exactly one** winning opening move.

All paper-specific definitions, lemmas, propositions, and theorems live inside `namespace Papers.arxiv_2605_23837`:

1. **Binary-matrix and three-row Chomp models (`Game.lean`)**:
   - Models Gale's finite `m × n` binary-matrix Chomp game on `Matrix (Fin m) (Fin n) (Fin 2)` (`chompInitialMatrix`, `IsLegalMatrixMove`, `applyMatrixMove`, poisoned top-left square `HasPoisonedSquare`, `IsChompMatrixPPos`, `IsChompMatrixNPos`, `IsWinningMatrixMove`) and proves the general strategy-stealing theorem (`isChompMatrixNPos_initial`) for `1 < m * n`.
   - Models nonincreasing three-row Chomp positions `[p, q, r]` (`ChompPos`, `p ≥ q ≥ r ≥ 0`) with row-reduction moves (`reduceRow1`, `reduceRow2`, `reduceRow3`, `ChompMove`), connects non-poisoned play directly to the impartial normal-play game digraph `nonemptyChompDigraph` (`Digraph.IsPPosition`, `Digraph.IsNPosition`), and establishes an explicit bijection between legal moves on `3 × n` Chomp matrices and three-row positions (`matrixMoveEquivChompMove`, `isChompMatrixPPos_toMatrix_iff`, `existsUnique_isWinningMatrixMove_iff`).
2. **Encoded P-positions, recurrence, and local interval blocking (`Recurrence.lean`)**:
   - Proves existence and uniqueness of the encoded P-position parameter `p > r` for every `0 ≤ r ≤ q` (`encoded_pPos_existsUnique`), defines `encodedPPos` (`f(q, r)`), defines the row-blocked, column-blocked, and combined blocked sets (`rowBlocked`, `colBlocked`, `blocked`) together with positive minimum excluded value `posMex` and `IsMexCell`, and derives the Brouwer–Horváth–Molnár-Sáska–Szabó recurrence (`encodedPPos_recurrence`).
   - Proves mex-cell saturation (`isMexCell_and_Icc_subset_blocked`), fixed-`q` distinctness and non-attacking properties (`encodedPPos_inj_of_le`, `encodedPPos_ne_of_lt`, `notMem_rowBlocked_of_encodedPPos_eq`), the interval-blocking lemma (`Ioo_subset_colBlocked`, `Icc_subset_colBlocked`), and the rightmost-hole lemma (`le_encodedPPos_of_rightmost_hole`).
3. **Diagonal maximality, row-start propagation, positive-integer partition, and main theorem (`MainTheorem.lean`)**:
   - Proves that `encodedPPos q q` maximizes `encodedPPos q r` over `0 ≤ r ≤ q` (`encodedPPos_le_diag`, `encodedPPos_diag_eq_sup'`, `lt_encodedPPos_diag`), that `a ↦ encodedPPos a a` is injective (`encodedPPos_diag_injective`), and that row-starts `encodedPPos p r = p` propagate into `colBlocked q r` across all `r < q < p` (`mem_colBlocked_of_encodedPPos_eq`).
   - Proves that diagonal values `diagValues` (`D = {f(a, a) : a ≥ 0}`) and row-starts `rowStarts` (`S = {p ≥ 1 : ∃ r < p, f(p, r) = p}`) are disjoint (`disjoint_diagValues_rowStarts`) and partition all positive integers (`diagValues_union_rowStarts`, `mem_diagValues_xor_mem_rowStarts`).
   - Proves the main uniqueness theorem across all three representations:
     - `unique_winning_opening_move`: for every `n > 0`, `rectPos n` (`[n, n, n]`) has a unique winning opening move in `ChompPos`;
     - `unique_winning_opening_matrix_move`: for every `n > 0`, `chompInitialMatrix 3 n` has a unique winning opening move `(i, j) : Fin 3 × Fin n`;
     - `unique_winning_opening_digraph_move`: for every `n > 0`, `⟨rectPos n, hn⟩` has a unique P-position out-neighbor in `nonemptyChompDigraph`;
     alongside explicit evaluations and benchmarks for `n = 1, 2, 3, 4, 5` (`opening_move_benchmarks`).

## Section-to-Module Mapping

| Paper section | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Binary-matrix Chomp, `[p, q, r]` row reductions, strategy-stealing | `Papers/arxiv_2605_23837/Game.lean` | `chompInitialMatrix`, `IsChompMatrixPPos`, `isChompMatrixNPos_initial`, `ChompPos`, `ChompMove`, `IsPPos`, `isNPos_rectPos`, `matrixMoveEquivChompMove` |
| Section 1 (Theorem 1.1) | `\label{thm:main}` (Unique opening move) | `Papers/arxiv_2605_23837/MainTheorem.lean` | `unique_winning_opening_move`, `unique_winning_opening_matrix_move`, `unique_winning_opening_digraph_move` |
| Section 2 (The recurrence) | `\label{lem:encodedexistence}`, `\label{lem:nonattacking}` | `Papers/arxiv_2605_23837/Recurrence.lean` | `encoded_pPos_existsUnique`, `encodedPPos`, `rowBlocked`, `colBlocked`, `blocked`, `posMex`, `encodedPPos_recurrence`, `isMexCell_and_Icc_subset_blocked`, `encodedPPos_inj_of_le`, `encodedPPos_ne_of_lt`, `notMem_rowBlocked_of_encodedPPos_eq` |
| Section 3 (A local blocking principle) | `\label{lem:intervalblocking}`, `\label{lem:rightmosthole}` | `Papers/arxiv_2605_23837/Recurrence.lean` | `Ioo_subset_colBlocked`, `Icc_subset_colBlocked`, `le_encodedPPos_of_rightmost_hole` |
| Section 4 (Separating diagonal values and row-starts) | `\label{lem:diagonalmax}`, `\label{prop:partition}` | `Papers/arxiv_2605_23837/MainTheorem.lean` | `encodedPPos_le_diag`, `encodedPPos_diag_eq_sup'`, `lt_encodedPPos_diag`, `mem_colBlocked_of_encodedPPos_eq`, `diagValues`, `rowStarts`, `disjoint_diagValues_rowStarts`, `mem_diagValues_xor_mem_rowStarts`, `opening_move_benchmarks` |
| Umbrella | Re-export of all modules | `Papers/arxiv_2605_23837.lean` | — |
