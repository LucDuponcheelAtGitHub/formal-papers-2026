# Formalization of `arXiv:2605.28570v2` — *Ten Squares Force an Overlap*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No substantive mathematical divergences from the source manuscript.

## Source & Attribution

- **Title**: *Ten Squares Force an Overlap*
- **Author**: Jeffrey Shallit (School of Computer Science, University of Waterloo)
- **Copyright**: Copyright © 2026 Jeffrey Shallit (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2605.28570 (`arXiv:2605.28570v2`; TeX source in `arxiv3.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical URL: https://creativecommons.org/licenses/by/4.0/ ; legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2605_28570.lean` and `Papers/arxiv_2605_28570/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2605.28570v2`; mathematical definitions, statements, and proofs have been translated into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2605_28570.lean` (`Papers.arxiv_2605_28570`)
- **Formalized version**: `arXiv:2605.28570v2`
- **Coverage**: Complete, unconditional formalization of all definitions, lemmas, propositions, theorems, and optimality/breadth-first-search witnesses in `arxiv3.tex` (`arXiv:2605.28570v2`). Section 4 ("Larger exponents") consists solely of brief literature remarks citing Karhumäki–Shallit (2004) and Currie–Rampersad (2010) and states no formal declarations.

## Mathematical Overview

1. **Thue–Morse Overlap Preservation, Restivo–Salemi Factorization, and Binary Squares (`PaperLib/Combinatorics/Words/OverlapFree.lean`)**:
   - Formalizes finite squares (`List.IsWordSquare`), finite overlaps (`List.IsWordOverlap`), squarefree and overlap-free finite and right-infinite words (`List.IsSquarefreeWord`, `List.IsOverlapFreeWord`, `List.IsSquarefreeInf`, `List.IsOverlapFreeInf`), and Thue–Morse morphism properties (`TauCeti.thueMorseMorphism.expandWord`): overlap-freeness preservation, boundary overlap propagation, and square lifting (`x ++ x = μ(y) → x = μ(t) ∧ y = t ++ t`).
   - Proves the Restivo–Salemi factorization theorem (`List.exists_restivoSalemi_factorization`) over `List.restivoSalemiBoundary = {[], [false], [true], [false, false], [true, true]}` and uniqueness for binary words of length at least `7` (`List.restivoSalemi_factorization_unique`).
   - Proves the Thue / Shelton–Soni characterization of overlap-free binary squares (`List.isOverlapFreeWord_and_isWordSquare_iff`) via cyclic rotations of iterates of `List.baseOverlapFreeSquares = {00, 11, 010010, 101101}` and deduces the dyadic length law `2 ^ i` or `3 * 2 ^ i` for `i ≥ 1` (`List.exists_length_of_isOverlapFreeWord_isWordSquare`).
2. **Bean–Ehrenfeucht–McNulty Ternary Squarefree Continuum (`PaperLib/Combinatorics/Words/TernarySquarefree.lean`)**:
   - Constructs Thue's ternary sequence `List.thueTernaryWord : ℕ → Fin 3` from adjacent transitions of `TauCeti.thueMorse` and proves its squarefreeness.
   - Modulates `0`-positions at `4k + 1` by arbitrary bit streams `β : ℕ → Bool` and applies a comma-free `18`-uniform ternary morphism (`List.ternaryContinuumWord`) to prove that the set of squarefree right-infinite words over `Fin 3` is uncountable (`List.not_countable_ternary_squarefree_factors`).
3. **Shifted Square Roots, Extendability Indicators, and Base-Square Breadth-First Search (`Papers/arxiv_2605_28570/Lemmas.lean`)**:
   - Proves that if `[a] ++ (x ++ x) ++ [b] = μ(y)` for nonempty binary words `x, y` with `y` overlap-free, then `x ∈ Papers.arxiv_2605_28570.shortOddSquareRoots = {0, 1, 010, 101}` (`Papers.arxiv_2605_28570.mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord`).
   - Defines the single-letter overlap-free extendability indicators `Papers.arxiv_2605_28570.leftOverlapFreeExt` ($L$) and `Papers.arxiv_2605_28570.rightOverlapFreeExt` ($R$), and proves that doubled Restivo–Salemi boundaries `[a, a]` on overlap-free words of length `≥ 16` force $L(w) = 0$ (respectively $R(w) = 0$).
   - Certifies the breadth-first search over products of `List.baseOverlapFreeSquares`: every product of `9` or more blocks contains an overlap (`Papers.arxiv_2605_28570.not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares`), while `8`-block products exist (`Papers.arxiv_2605_28570.eightBaseOverlapFreeSquaresWitness`) and admit no overlap-free one-letter extension on either side (`Papers.arxiv_2605_28570.not_extendable_flatten_of_eight_baseOverlapFreeSquares`).
4. **Ten Binary Squares Force an Overlap (`Papers/arxiv_2605_28570/MainTheorem.lean`)**:
   - Proves by strong induction on `|w|` that every overlap-free concatenation `w = blocks.flatten` of binary squares satisfies `blocks.length + leftOverlapFreeExt w + rightOverlapFreeExt w ≤ 9` (`Papers.arxiv_2605_28570.length_add_overlapFreeExt_flatten_le_nine`, `Papers.arxiv_2605_28570.length_add_overlapFreeExt_le_nine`).
   - Deduces that every concatenation of `10` or more binary squares contains an overlap (`Papers.arxiv_2605_28570.not_isOverlapFreeWord_flatten_of_ten_le_squares`, `Papers.arxiv_2605_28570.exists_infix_isWordOverlap_of_ten_le_squares`), and verifies Shallit's length-`48` `9`-square overlap-free witness `Papers.arxiv_2605_28570.nineBinarySquaresWitness`, establishing `10` as the sharp threshold (`Papers.arxiv_2605_28570.isLeast_squares_forcing_overlap`).
5. **Uncountably Many Overlap-Free Infinite Ternary Square Concatenations (`Papers/arxiv_2605_28570/InfiniteTernary.lean`)**:
   - Formalizes infinite concatenations of finite squares (`Papers.arxiv_2605_28570.IsInfSquareConcat`) and the `2`-uniform letter-doubling morphism `Papers.arxiv_2605_28570.doubleLettersInf` ($h(a) = aa$), proving that doubling any squarefree right-infinite word produces an overlap-free infinite concatenation of squares (`Papers.arxiv_2605_28570.IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf`).
   - Combines injectivity of `Papers.arxiv_2605_28570.doubleLettersInf` with the Bean–Ehrenfeucht–McNulty theorem to prove that over `Fin 3` there are uncountably many overlap-free right-infinite words that are concatenations of squares (`Papers.arxiv_2605_28570.not_countable_ternary_overlapFree_infSquareConcat`).

## Section-to-Module Mapping

| Paper Section & Item (`arxiv3.tex`) | Module | Primary Declarations |
|:--- |:--- |:--- |
| Sec. 1, Definitions (squares, overlaps, squarefree, overlap-free, $\mu$) | `PaperLib/Combinatorics/Words/OverlapFree.lean` | `List.IsWordSquare`, `List.IsWordOverlap`, `List.IsSquarefreeWord`, `List.IsOverlapFreeWord`, `TauCeti.thueMorseMorphism` |
| Sec. 1 & 3, Theorem 1 (threshold 10 for overlaps, lines 108–112, 434–444) | `Papers/arxiv_2605_28570/MainTheorem.lean` | `Papers.arxiv_2605_28570.not_isOverlapFreeWord_flatten_of_ten_le_squares`, `Papers.arxiv_2605_28570.exists_infix_isWordOverlap_of_ten_le_squares`, `Papers.arxiv_2605_28570.nineBinarySquaresWitness`, `Papers.arxiv_2605_28570.exists_nine_squares_isOverlapFreeWord`, `Papers.arxiv_2605_28570.forall_squares_not_isOverlapFreeWord_iff_ten_le`, `Papers.arxiv_2605_28570.isLeast_squares_forcing_overlap` |
| Sec. 2, Lemma 2 (Thue–Morse overlap preservation, lines 133–144) | `PaperLib/Combinatorics/Words/OverlapFree.lean` | `List.isOverlapFreeWord_expandWord_thueMorseMorphism_iff`, `List.not_isOverlapFreeWord_cons_not_expandWord_thueMorseMorphism`, `List.not_isOverlapFreeWord_expandWord_thueMorseMorphism_append`, `List.exists_eq_expandWord_thueMorseMorphism_of_append_self` |
| Sec. 2, Lemma 3 (Restivo–Salemi factorization, lines 163–169) | `PaperLib/Combinatorics/Words/OverlapFree.lean` | `List.restivoSalemiBoundary`, `List.exists_restivoSalemi_factorization`, `List.restivoSalemi_factorization_unique` |
| Sec. 2, Lemma 4 (overlap-free binary squares, lines 176–183) | `PaperLib/Combinatorics/Words/OverlapFree.lean` | `List.baseOverlapFreeSquares`, `List.isOverlapFreeWord_and_isWordSquare_iff`, `List.exists_length_of_isOverlapFreeWord_isWordSquare` |
| Sec. 2, Lemma 5 (shifted square roots under $\mu$, lines 198–202) | `Papers/arxiv_2605_28570/Lemmas.lean` | `Papers.arxiv_2605_28570.shortOddSquareRoots`, `Papers.arxiv_2605_28570.mem_shortOddSquareRoots_of_cons_sq_snoc_eq_expandWord` |
| Sec. 2, Definitions of $L(w)$ and $R(w)$ (lines 226–234) | `Papers/arxiv_2605_28570/Lemmas.lean` | `Papers.arxiv_2605_28570.leftOverlapFreeExt`, `Papers.arxiv_2605_28570.rightOverlapFreeExt` |
| Sec. 2, Lemma 6 (vanishing extendability at doubled boundaries, lines 235–244) | `Papers/arxiv_2605_28570/Lemmas.lean` | `Papers.arxiv_2605_28570.leftOverlapFreeExt_eq_zero_of_restivoSalemi_double`, `Papers.arxiv_2605_28570.rightOverlapFreeExt_eq_zero_of_restivoSalemi_double` |
| Sec. 2, Lemma 7 & Table 1 (BFS over base squares, lines 259–299) | `Papers/arxiv_2605_28570/Lemmas.lean` | `Papers.arxiv_2605_28570.not_isOverlapFreeWord_flatten_of_nine_le_baseOverlapFreeSquares`, `Papers.arxiv_2605_28570.not_extendable_flatten_of_eight_baseOverlapFreeSquares`, `Papers.arxiv_2605_28570.leftOverlapFreeExt_and_rightOverlapFreeExt_eq_zero_of_eight_baseOverlapFreeSquares`, `Papers.arxiv_2605_28570.eightBaseOverlapFreeSquaresWitness` |
| Sec. 3, Theorem 8 (square-count plus extendability bound, lines 304–309) | `Papers/arxiv_2605_28570/MainTheorem.lean` | `Papers.arxiv_2605_28570.length_add_overlapFreeExt_flatten_le_nine`, `Papers.arxiv_2605_28570.length_add_overlapFreeExt_le_nine`, `Papers.arxiv_2605_28570.length_add_overlapFreeExt_nineBinarySquaresWitness` |
| Sec. 4, Literature remarks on larger exponents (lines 446–458) | — | Narrative literature context only (no formal statements in source) |
| Sec. 5, Proposition 9 (ternary infinite square concatenations, lines 461–512) | `Papers/arxiv_2605_28570/InfiniteTernary.lean` | `Papers.arxiv_2605_28570.IsInfSquareConcat`, `Papers.arxiv_2605_28570.doubleLettersInf`, `Papers.arxiv_2605_28570.IsSquarefreeInf.isOverlapFreeInf_doubleLettersInf`, `Papers.arxiv_2605_28570.not_countable_setOf_isSquarefreeInf_fin_three`, `Papers.arxiv_2605_28570.not_countable_ternary_overlapFree_infSquareConcat`, `Papers.arxiv_2605_28570.isOverlapFreeInf_and_isInfSquareConcat_doubleLetters_thueTernaryWord` |
