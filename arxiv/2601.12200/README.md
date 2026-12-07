# Computing Maximal Repeating Subsequences in a String (`arXiv:2601.12200`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Computing Maximal Repeating Subsequences in a String* by Mingyang Gong, Adiesha Liyanage, Braeden Sopp, and Binhai Zhu (`arXiv:2601.12200`).

All compiled definitions, observations, lemmas, theorems, corollaries, algorithms, and illustrative examples of `arXiv:2601.12200`—including a self-contained $O(k N \log N)$ constrained maximal common subsequence subroutine—are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Computing Maximal Repeating Subsequences in a String*
- **Author(s)**: Mingyang Gong, Adiesha Liyanage, Braeden Sopp, Binhai Zhu
- **Copyright**: Copyright © 2026 Mingyang Gong, Adiesha Liyanage, Braeden Sopp, Binhai Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.12200 (`arXiv:2601.12200v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

All declarations live under `namespace Papers.arxiv_2601_12200` and are exported through [`Papers/arxiv_2601_12200.lean`](Papers/arxiv_2601_12200/). Running times are modeled explicitly in `Cslib.Algorithms.Lean.TimeM ℕ` (reusing `Cslib.Algorithms.Lean.TimeM.mergeSort` for sorting) over an arbitrary linearly ordered alphabet `[LinearOrder α]`, using 0-indexed half-open string slices `slice S a b = (S.drop a).take (b - a)`.

- [`Defs.lean`](Papers/arxiv_2601_12200/Defs.lean): Core definitions (`slice`, `repeatList`, `IsCommonSubseq`, `IsMaximalCommonSubseq`, `IsCommonSubseqFamily`, `IsMaximalCommonSubseqFamily`, `IsSquareSubseq`, `IsMaximalSquareSubseq`, `IsRightExtendable`, `IsLeftExtendable`, `IsInnerExtendable`, `Alignment`, `IsKRepeating`, `IsMaximalKRepeating`, `occPositions`, `leftmostAnchor`, `nextPt`, `prevPt`, `IsSigmaStart`, `IsSigmaSplitPoint`), Observations 2.1, 2.2, 4.1, and Lemma 3.1.
- [`OccTable.lean`](Papers/arxiv_2601_12200/OccTable.lean): Sorted `(character, position)` occurrence tables built via `Cslib.Algorithms.Lean.TimeM.mergeSort` in $O(n \log n)$ time, $O(\log n)$ binary-search successor/predecessor queries (`tableNextM`, `tablePrevM`), linear-time greedy subsequence matching (`greedyPrefixLenM`, `isSublistM`, `leftmostAnchorM`, `occPositionsM`), and $O(n \log n)$ repeated-letter detection (`findRepeatedLetterM`).
- [`ConstrainedMCS.lean`](Papers/arxiv_2601_12200/ConstrainedMCS.lean): Self-contained $O(k N \log N)$ constrained maximal common subsequence algorithm `mkcsM` (matching Hirota–Sakai 2023) and its $k = 2$ specialization `mcsM` (matching Sakai 2018), proved correct and time-bounded under standard Lean axioms via an exact potential function on per-string scan cursors and an `argmin`-gap advancement rule.
- [`MaximalSquare.lean`](Papers/arxiv_2601_12200/MaximalSquare.lean): Section 3 Algorithms 1–2 (`computeY1M`/`computeX1M` and `computeZ2M`/`computeX2M`/`computeMaximalSquareSubseqM`), Lemmas 3.2–3.6, Theorem 3.1 ($O(n \log n)$ maximal square subsequence), and verified Examples 1–3 (`example_1_2_3_witness`).
- [`SigmaStarts.lean`](Papers/arxiv_2601_12200/SigmaStarts.lean): Appendix A Algorithm 4 (`enumPossibleDivisionsM`, `enumPotentialSigmaStartsM`), Lemma A.1, Corollary A.1, the Section 4.1 equivalence between $\sigma$-starts and $\sigma$-split points, and Lemmas 4.1–4.3.
- [`MaximalKRepeating.lean`](Papers/arxiv_2601_12200/MaximalKRepeating.lean): Section 4.3 Algorithm 3 (`extendKRepSubseqM`), Theorem 4.1 ($O(\binom{R+k}{k} k n \log n)$ constrained extension), Corollary 4.1 (`findMaximalKRepeatingM`, $O(k \binom{2k-1}{k} n \log n)$ time), the abstract bound $k \binom{2k-1}{k} < k \cdot 4^k$, and a concrete verified ground witness for $k = 3$ (`k_repeating_witness_k3`).

## Source-to-Lean Coverage Map

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2601_12200.*`) | Module |
| :--- | :--- | :--- |
| Section 2: Common / Maximal Common Subsequence | `IsCommonSubseq`, `IsMaximalCommonSubseq`, `IsCommonSubseqFamily`, `IsMaximalCommonSubseqFamily` | `Defs.lean` |
| Observation 2.1 (`obser00`, L161) | `observation_2_1_augment_commonSubseq` | `Defs.lean` |
| Definition 2.1 (`def01`, L176): Square / Maximal Square Subsequence, Extendability | `IsSquareSubseq`, `IsMaximalSquareSubseq`, `IsRightExtendable`, `IsLeftExtendable`, `IsInnerExtendable`, `isMaximalSquareSubseq_iff_not_extendable` | `Defs.lean` |
| Observation 2.2 (`obser01`, L188) | `observation_2_2_exists_maximalSquareSubseq_count` | `Defs.lean` |
| Section 2 / 4.3: Constrained `MCS` & `MkCS` (Sakai 2018; Hirota–Sakai 2023) | `mkcsM`, `mkcsM_correct`, `mkcsM_time_le`, `mcsM`, `mcsM_correct`, `mcsM_time_le` | `ConstrainedMCS.lean` |
| Algorithm 1 (`Approx1`, L230) | `computeY1M`, `computeX1M`, `computeY1M_square_and_rep`, `computeY1M_time_le` | `MaximalSquare.lean` |
| Lemma 3.1 (`lemma01`, L262) | `lemma_3_1_sublist_double_iff`, `sublist_repeatList_iff` | `Defs.lean` |
| Lemma 3.2 (`lemma02`, L277) | `lemma_3_2_first_char_eq` | `MaximalSquare.lean` |
| Lemma 3.3 (`lemma03`, L296) | `lemma_3_3_not_rightExtendable` | `MaximalSquare.lean` |
| Lemma 3.4 (`lemma04`, L335) | `lemma_3_4_not_innerExtendable` | `MaximalSquare.lean` |
| Definition 3.1 (`def02`, L352) | `leftmostAnchor`, `leftmostAnchor_eq_some_iff`, `leftmostAnchor_eq_none_iff`, `leftmostAnchorM` | `Defs.lean`, `OccTable.lean` |
| Algorithm 2 (`Approx2`, L391) | `computeZ2M`, `computeX2M`, `computeMaximalSquareSubseqM`, `computeZ2M_maximal`, `computeZ2M_time_le` | `MaximalSquare.lean` |
| Examples 1, 2, 3 (`ex01`–`ex03`, L251, L361, L419) | `example_1_2_3_witness` | `MaximalSquare.lean` |
| Lemma 3.5 (`lemma05`, L434) | `lemma_3_5_not_leftExtendable` | `MaximalSquare.lean` |
| Lemma 3.6 (`lemma06`, L469) | `lemma_3_6_not_innerExtendable` | `MaximalSquare.lean` |
| Theorem 3.1 (`thm01`, L483) | `theorem_3_1_maximalSquareSubseq_of_letter`, `theorem_3_1_maximalSquareSubseq` | `MaximalSquare.lean` |
| Definition 4.1 (`def:alignment`, L501) | `Alignment`, `sublist_iff_nonempty_alignment` | `Defs.lean` |
| Definitions 4.2–4.3 (`def:krepsubsequence`, `def:maximalkrepsubsequence`, L512–525) | `IsKRepeating`, `IsMaximalKRepeating`, `isMaximalSquareSubseq_iff_isMaximalKRepeating_two` | `Defs.lean` |
| Section 4.1: `Next_S` and `Prev_S` (L533–537) | `nextPt`, `prevPt`, `nextPtM`, `prevPtM` | `Defs.lean`, `MaximalKRepeating.lean` |
| Definitions 4.4–4.5 (`def:sigmastart`, `def:sigmasplitpoint`, L539–558) | `IsSigmaStart`, `IsSigmaSplitPoint`, `isSigmaStart_iff_isSigmaSplitPoint` | `Defs.lean`, `SigmaStarts.lean` |
| Observation 4.1 (`obs:prefix-suffix-extend`, L571) | `observation_4_1_prefix_suffix_extend` | `Defs.lean` |
| Lemma 4.1 (`lemma:EnumeratePotentialcorrectness`, L708) | `lemma_4_1_card_sigmaStarts_le`, `lemma_4_1_card_sigmaStarts_eq` | `SigmaStarts.lean` |
| Lemma 4.2 (`lemma:bicond-krep`, L727) | `lemma_4_2_isKRepeating_iff_exists_sigmaSplitPoint` | `SigmaStarts.lean` |
| Lemma 4.3 (`lemma:split-implies-split`, L765) | `lemma_4_3_sigmaSplitPoint_of_sublist` | `SigmaStarts.lean` |
| Algorithm 3 (`algo:extend-k-repeating`, L792) | `extendKRepStepM`, `extendKRepLoopM`, `extendKRepSubseqM` | `MaximalKRepeating.lean` |
| Theorem 4.1 (`thm:kextendcorrectness`, L821) | `theorem_4_1_extendKRepSubseq` | `MaximalKRepeating.lean` |
| Corollary 4.1 (`cor:correctnessoffindone`, L878) | `findMaximalKRepeatingM`, `corollary_4_1_findMaximalKRepeating` | `MaximalKRepeating.lean` |
| Abstract / Section 1 upper bound (L91) | `k_mul_choose_lt_k_mul_four_pow` | `MaximalKRepeating.lean` |
| Algorithm 4 (`algo:starsandbars`, L1008) | `enumPossibleDivisionsM`, `enumPotentialSigmaStartsM` | `SigmaStarts.lean` |
| Lemma A.1 (`lemma:EnumeratePotentialcorrectness2`, L1035) | `lemma_A_1_enumPotentialSigmaStarts` | `SigmaStarts.lean` |
| Corollary A.1 (`lemma:EnumeratePotentialcorrectnessX`, L1089) | `corollary_A_1_enumPotentialSigmaStarts_of_kRepeating` | `SigmaStarts.lean` |

## Upstream Libraries Reused

- `Mathlib`: `List.Sublist` (`<+`), `Nat.clog`, `Nat.choose`, `Finset.sum`, `Set.ncard`, `Prod.Lex`.
- `Cslib`: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`) and `Cslib.Algorithms.Lean.TimeM.mergeSort` (`Cslib.Algorithms.Lean.Sort.Merge`).
