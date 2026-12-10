# Formalization of arXiv:2610.18199v1 — *A counting proof for the smallest critical set in a Latin square*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No substantive divergences from the source paper. Both main theorems and all supporting algebraic,
dummy-removal, and small-order example arguments are formalized faithfully and proved using only
standard Lean axioms. Theorem B (`scsOrder_eq_scs_cyclicSquare`, `scsOrder_eq_sq_div_four`, and
`scs_cyclicSquare`) is proved for all `n : ℕ`, generalizing the preprint's `n ≥ 1` hypothesis (the
`n = 0` case holds trivially with `0 ^ 2 / 4 = 0`).

## Source & Attribution

- **Title**: *A counting proof for the smallest critical set in a Latin square*
- **Author**: Richard Bean (Cyber Research Centre, University of Queensland, 4072, Australia; the
  preprint's Appendix A also discloses substantial AI-assisted mathematical development and writing
  using OpenAI Codex `gpt-6-astra` and Anthropic Claude `claude-opus-5-5` under the author's
  direction)
- **Copyright**: Copyright © 2026 Richard Bean (retained under the Creative Commons license; no
  explicit copyright notice line appears in `qu2.tex`)
- **Source**: <https://arxiv.org/abs/2610.18199> (`arXiv:2610.18199v1`, dated 13 October 2026,
  `math.CO`; compiled TeX source in `qu2.tex` with license metadata
  in `SOURCE_LICENSE.txt`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties; see Section 5 of CC
  BY 4.0 at <https://creativecommons.org/licenses/by/4.0/legalcode>.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2610_18199.lean`,
  `Papers/arxiv_2610_18199/*.lean`, and `Papers/arxiv_2610_18199/README.md`) is an AI-generated
  adaptation of Richard Bean's preprint `arXiv:2610.18199v1`, translating and formalizing its
  mathematical definitions, statements, and proofs in Lean 4 (repository Lean code is licensed under
  Apache-2.0). No endorsement by, or affiliation with, the original author or copyright holder is
  implied.

## Mathematical Scope

- **Umbrella Target**: `Papers.arxiv_2610_18199` ([`Papers/arxiv_2610_18199.lean`](Papers/arxiv_2610_18199/))
- **Reused Infrastructure**: Built directly on `Mathlib`, `TauCeti`, and the reusable Latin-square
  definitions and critical-set theory in `PaperLib.Combinatorics.LatinSquare`
  (`CriticalSet.lean` and `CompletionGraph.lean`).
- **Scope & Coverage**: All mathematical definitions (`cyclicSquare`, `cornerSet`, `TagParityAlg`,
  `matchingSum`, `matchingIdeal`, `removeMarkedEntry`, `tableAfterRemovals`), all main theorems
  (Theorem A and Theorem B — proved for all `n : ℕ`, generalizing `n ≥ 1`), all algebraic parity
  and dummy-removal steps, and all counting-argument verifications for the paper's worked examples
  (`P_3`, `P_4`, `P_5`, `P_6`, `P_7`, `Q_5`, `C_3`, including exact `completionCount exampleP3 = 4`,
  row expressions, non-Latin repeated-tag cancellation, post-removal lower-bound sums, evenness,
  and `2 ≤ completionCount`) are formalized. Parenthetical brute-force enumeration numbers quoted
  in the preprint for `P_4` (`8`), `P_5` (`48`), `P_6` (`812`), `P_7` (`47,272`), and `Q_5`
  (`1,344`) are external computational remarks outside the paper's proof and are not computed by
  exhaustive search in Lean; evenness and `2 ≤ completionCount` are proved directly for each of
  them. Appendices A and B contain development and bibliographic narrative only.

## Highlights

- **Parity Theorem (Theorem A, Section 10)**:
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt` (on `Fin n`) and
  `Papers.arxiv_2610_18199.even_completionCount_of_filledCellCount_lt_card` (on any finite carrier
  `[Fintype α]`) prove that every partial Latin square with strictly fewer than `⌊n^2 / 4⌋` filled
  cells has an even number of completions. Immediate consequences prove `2 ≤ completionCount P` and
  existence of a distinct completion `L' ≠ L` whenever `P` extends to a Latin square `L`, together
  with the defining-set lower bound `sq_div_four_le_filledCellCount_of_isDefiningSet`,
  `sq_div_four_le_scs`, and `sq_div_four_le_scsOrder`.
- **Modulo-2 Square-Free Tag Algebra & Dummy Removal (Sections 3–6)**:
  `TagParityAlg n` models the quotient `MvPolynomial (Fin n × Fin n) (ZMod 2) ⧸ tagSquareIdeal n`,
  proving `(1 + a)^2 = 1` when `parityConstantCoeff n a = 1`, `a^2 = 0` when
  `parityConstantCoeff n a = 0`, parity preservation on square-free monomials, and the pigeonhole
  ideal-power vanishing lemma `pow_span_eq_bot_of_sq_eq_zero_of_card_lt`. `RowExpressions` proves
  that the coefficient of `unsuppliedMonomial P` in the product of row matching sums equals
  `completionCount P` for both `tagTable n` (Equation (1)) and the dummy-marked
  `markedTagTable n`. `DummyRemoval` proves row/column addition invariance of `matchingIdeal`,
  single and iterated marked-entry removal (`removeMarkedEntry`, `tableAfterRemovals`), and the
  order-`3` checks `matchingSum_tableAfterRemovals_three_univ` and
  `matchingSum_tableAfterRemovals_three_topRow`.
- **Smallest Critical-Set Size (Theorem B, Section 11)**:
  `CornerSets` constructs the cyclic Latin square `cyclicSquare n` (`B_n`) and two-triangle corner
  partial Latin square `cornerSet n` (`C_n`), constructs the explicit bijection
  `filledCellsCornerSetEquiv n : ↥(filledCells (cornerSet n)) ≃ Fin (n / 2) × Fin (n - n / 2)`
  giving `filledCellCount (cornerSet n) = n ^ 2 / 4`, and proves unique completion to
  `cyclicSquare n` (`isDefiningSet_cornerSet`, `completionCount_cornerSet`) by top-to-bottom,
  right-to-left elimination. `MainTheorems` then establishes `isCriticalSet_cornerSet`,
  `scs_cyclicSquare`, `scsOrder_eq_sq_div_four`, and `scsOrder_eq_scs_cyclicSquare` for all
  `n : ℕ`.
- **Worked Examples (Sections 2 and 7–9)**:
  `SmallOrderExamples` and `MainTheorems` define `exampleP3`–`exampleP7`, `exampleQ5`, and
  `nonLatinExampleP3`, verify `completionCount exampleP3 = 4`, check `matchingSum` for the top row
  of `P_3`, verify `nonLatinExampleP3_tagProd_eq_zero`, verify the post-removal sums `5, 5, 10, 10,
  17, 12` (and `4` for `C_3`), and deduce `Even (completionCount ...)` and `2 ≤ completionCount ...`.

## Module Architecture & Source Mapping

| Module | Lines | Role & Source Coverage (`qu2.tex`) |
|:--- | ---: |:--- |
| [`CornerSets.lean`](Papers/arxiv_2610_18199/CornerSets.lean) | 366 | Cyclic square `B_n`, corner set `C_n`, exact count `n^2 / 4`, unique completion (Sections 1, 10, and 11). |
| [`ParityRules.lean`](Papers/arxiv_2610_18199/ParityRules.lean) | 319 | Modulo-2 square-free tag quotient `TagParityAlg`, squaring rules, coefficient parity, pigeonhole ideal vanishing (Sections 4 and 10). |
| [`SmallOrderExamples.lean`](Papers/arxiv_2610_18199/SmallOrderExamples.lean) | 390 | Partial squares `P_3`–`P_7`, `Q_5` and exact 4-completion proof for `P_3` (Sections 2 and 7–9). |
| [`RowExpressions.lean`](Papers/arxiv_2610_18199/RowExpressions.lean) | 761 | `matchingSum`, `tagTable`, `markedTagTable`, `unsuppliedMonomial`, Equation (1), dummy-entry coefficient invariance (Sections 3 and 5). |
| [`DummyRemoval.lean`](Papers/arxiv_2610_18199/DummyRemoval.lean) | 990 | Row/column additions, `matchingIdeal`, `removeMarkedEntry`, `tableAfterRemovals`, order-`3` check (Section 6). |
| [`MainTheorems.lean`](Papers/arxiv_2610_18199/MainTheorems.lean) | 663 | Theorems A & B, section threshold/example verifications (Sections 8–11). |
| [`Papers/arxiv_2610_18199.lean`](Papers/arxiv_2610_18199/) | 130 | Public umbrella exporting all six modules with source index. |
| **Total** | **3,619** | Six implementation modules plus umbrella `Papers/arxiv_2610_18199.lean`. |

## Related formalizations

- [https://github.com/RichardBean/latin-quarter-lean](https://github.com/RichardBean/latin-quarter-lean) — Independent Lean 4 formalization referencing arXiv:2610.18199.
