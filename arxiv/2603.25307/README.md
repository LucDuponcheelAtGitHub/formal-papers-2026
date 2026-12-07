# A Linear-Size Block-Partition Fibonacci Encoding for Gödel Numbering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zoltán Sóstai, *"A Linear-Size Block-Partition Fibonacci Encoding for Gödel Numbering"* (`arXiv:2603.25307v1`, compiled from `main.tex`).

All definitions, theorems, lemmas, propositions, tables, and worked examples in the compiled preprint are formalized in `namespace Papers.arxiv_2603_25307` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *A Linear-Size Block-Partition Fibonacci Encoding for Gödel Numbering*
- **Author(s)**: Zoltán Sóstai
- **Copyright**: Copyright © 2026 Zoltán Sóstai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25307 (`arXiv:2603.25307v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every public declaration in `Papers.arxiv_2603_25307` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source precision note (`ex:s0eqs0`)**: Example 3.4 notes that the prime-power Gödel code of `S(0)=S(0)` produces *"approximately 49 digits"*; [`primePowerEncode_s0eqs0_digits`](Papers/arxiv_2603_25307/Comparisons.lean) establishes the exact decimal digit count `48` alongside [`example_s0eqs0_digits`](Papers/arxiv_2603_25307/Correctness.lean) (`21` digits).
- **Section 5.3 indexing discrepancy**: See [Formalization Notes](#formalization-notes) for a minor 0-based vs. 1-based indexing discrepancy in Section 5.3 (`main.tex:321`), repaired via `rightNest` and witnessed by `oneIndexedRightNest_not_injective_two`.
- **Non-theorem discussion in the source**: Remark 1.1 (`rem:fibonacci-coding`, background contrast with Fraenkel's binary Fibonacci coding), Section 1's syntactic scope boundary (arithmetization of substitution/concatenation/diagonalization not developed in the paper), and Section 6's open problem on $\Delta_0$-definability in bounded arithmetic are narrative/open-ended remarks without formal claims.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2603_25307.lean`](Papers/arxiv_2603_25307/) | Root export module for `Papers.arxiv_2603_25307` |
| [`Defs.lean`](Papers/arxiv_2603_25307/Defs.lean) | Zeckendorf support `Finset ℕ` API, Theorem 2.1 (`thm:zeck`), Binet's formula and Fibonacci decimal-digit bounds via `Real.goldenRatio`, Definition 3.1 (`def:block`), Definition 3.2 (`def:encoding`) |
| [`Correctness.lean`](Papers/arxiv_2603_25307/Correctness.lean) | Lemma 4.1 (`lem:nonadj`), Theorem 4.2 (`thm:inj`), Definition 4.3 (`def:valid`), Lemma 4.4 (`lem:length`), Theorem 4.5 (`thm:decode` and `encodeEquiv`), 10-symbol `PeanoSymbol` alphabet, Table 1 gaps (`table1_gaps`), Examples 3.3 and 3.4 (`example_0eq0`, `example_s0eqs0`) |
| [`CarrylessPairing.lean`](Papers/arxiv_2603_25307/CarrylessPairing.lean) | Rosko's carryless pairing `carrylessPair`, injectivity, maximum Zeckendorf index law, right-nested sequence encoding `rightNest`, recurrence bounds, Proposition 5.3 (`prop:blowup`), symbol-code-5 recurrence (`example_code5_params`, `example_code5_recurrence`, `example_code5_vs_blockPartition`) |
| [`Complexity.lean`](Papers/arxiv_2603_25307/Complexity.lean) | Theorem 5.1 (`thm:linear`: `worstCaseDigits_bounds`, `worstCaseDigits_isTheta`), Theorem 5.2 (`thm:optimal`: `info_theoretic_lower_bound`, `optimal_code_length`, `overheadRatio`, `tendsto_worstCaseDigits_div_info_lower`, `overheadRatio_ten_approx`) |
| [`Comparisons.lean`](Papers/arxiv_2603_25307/Comparisons.lean) | Table 2 (`tab:comparison`: `baseKEncode_worstCaseDigits_bounds`, `worstCaseDigits_div_rightNest_tendsto_zero`, `primePowerEncode_injective`, `primePowerEncode_superlinear_digits`), `primePowerEncode_s0eqs0_digits`, Section 5.3 indexing witness (`oneIndexedRightNest_not_injective_two`) |

## Source Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1 (`\text{prime-power}`) | `primePowerEncode`, `primePowerEncode_pos`, `primePowerEncode_injective` |
| Section 2.1 (`Binet`) | `binet_formula`, `goldenRatio_pow_sub_two_le_fib`, `fib_le_goldenRatio_pow_sub_one`, `decimalDigits_bounds_of_fib_le_lt` |
| Section 2.2, Theorem 2.1 (`thm:zeck`) | `zeckendorfSupport`, `IsZeckendorfSupport`, `zeckendorf_unique`, `zeckendorf_greedy` |
| Section 3.1 (alphabet table) | `PeanoSymbol`, `peanoCode`, `encodePeano` |
| Section 3.2, Definition 3.1 (`def:block`) & Table 1 (`tab:encoding`) | `blockSize`, `blockIndex`, `gapIndex`, `positionBlock`, `table1_gaps` |
| Section 3.3, Definition 3.2 (`def:encoding`) | `encodedIndexList`, `encodedIndices`, `encode` |
| Section 3.3, Example 3.3 (`ex:0eq0`) | `example_0eq0_terms`, `example_0eq0`, `example_0eq0_decode` |
| Section 3.3, Example 3.4 (`ex:s0eqs0`) | `example_s0eqs0`, `example_s0eqs0_digits`, `primePowerEncode_s0eqs0_digits` |
| Section 4.1, Lemma 4.1 (`lem:nonadj`) | `encodedIndices_isZeckendorfSupport`, `zeckendorfSupport_encode`, `zeckendorf_encode` |
| Section 4.2, Theorem 4.2 (`thm:inj`) | `encode_injective` |
| Section 4.3, Definition 4.3 (`def:valid`) | `IsValidCode`, `isValidCode_iff_mem_range`, `isValidCode_iff_blocks` |
| Section 4.3, Lemma 4.4 (`lem:length`) | `recoverLength`, `length_recovery`, `length_recovery_max'` |
| Section 4.4, Theorem 4.5 (`thm:decode`) | `decodePos`, `decodeSymbolCode`, `decode`, `decode_encode`, `decode_unique`, `encodeEquiv` |
| Section 5.1, Theorem 5.1 (`thm:linear`) | `stringsOfLength`, `worstCaseDigits`, `encode_fib_bounds`, `decimalDigits_encode_bounds`, `worstCaseDigits_bounds`, `worstCaseDigits_isTheta` |
| Section 5.2, Theorem 5.2 (`thm:optimal`) | `info_theoretic_lower_bound`, `info_theoretic_worstCase_lower_bound`, `optimal_code_length`, `overheadRatio`, `tendsto_worstCaseDigits_div_info_lower`, `overheadRatio_ten_approx` |
| Section 5.3, Proposition 5.3 (`prop:blowup`) & example | `fibRank`, `delimiter`, `maxZeckIndex`, `carrylessPair`, `carrylessPair_injective`, `maxZeckIndex_carrylessPair`, `rightNest`, `rightNest_maxZeckIndex_step`, `rightNest_maxZeckIndex_bounds`, `rightNestWorstCaseDigits_isTheta`, `example_code5_params`, `example_code5_recurrence`, `example_code5_vs_blockPartition` |
| Section 5.4, Table 2 (`tab:comparison`) | `baseKEncode`, `baseKEncode_injOn`, `baseKEncode_worstCaseDigits_bounds`, `worstCaseDigits_div_rightNest_tendsto_zero`, `worstCaseDigits_lt_rightNestWorstCaseDigits_eventually`, `primePowerEncode_superlinear_digits` |

## Formalization Notes

### Source Notes and Errata (`arXiv:2603.25307v1`)

1. **Section 5.3 (`sec:blowup`, `main.tex:321`, `arXiv:2603.25307v1`) — 0-based vs. 1-based right-nested recurrence indexing**:
   - **Statement discrepancy**: The prose in Section 5.3 states: *"Formally, define $t_1 = a_m$ and $t_{j+1} = \pi(a_{m-j}, t_j)$ for $j = 1, \ldots, m-1$. The final code is $t_{m-1}$, requiring $m-1$ pairings. Let $M_j = \max Z(t_j)$ denote the largest Fibonacci index in the support after $j$ pairings."* Taking $t_1 = a_m$ literally with final code $t_{m-1}$ performs only $m - 2$ pairings rather than $m - 1$, ignores $a_1$ when $m \ge 2$ (and breaks injectivity already at $m = 2$), and gives $M_1 = \max Z(a_m) = 5$ for symbol code $5$ rather than $M_1 = 21$ as computed at `main.tex:344`. (Conversely, iterating $t_{j+1} = \pi(a_{m-j}, t_j)$ through $j = m - 1$ ends at $t_m$ rather than $t_{m-1}$.)
   - **Lean witness**: [`Papers.arxiv_2603_25307.oneIndexedRightNest`](Papers/arxiv_2603_25307/Comparisons.lean) models the literal `t_1 = a_m`, `t_{m-1}` output for `m >= 2`, and [`Papers.arxiv_2603_25307.oneIndexedRightNest_not_injective_two`](Papers/arxiv_2603_25307/Comparisons.lean) proves `oneIndexedRightNest [1, 5] = oneIndexedRightNest [2, 5]` together with `maxZeckIndex (oneIndexedRightNest [5, 5]) = 5`, contrasting with `rightNest [1, 5] != rightNest [2, 5]` and `maxZeckIndex (rightNest [5, 5]) = 21`.
   - **Repair**: Shifting to 0-based pairing index $t_0 = a_m$ and $t_{j+1} = \pi(a_{m-1-j}, t_j)$ for $j = 0, \ldots, m - 2$ yields final code $t_{m-1}$ after $m - 1$ pairings, matches the definition of $M_j = \max Z(t_j)$ as the largest index after $j$ pairings ($M_1 = 21$, $M_2 = 53$, $M_3 = 117$, $M_4 = 245$ in [`example_code5_recurrence`](Papers/arxiv_2603_25307/CarrylessPairing.lean)), and preserves Proposition 5.3 (`prop:blowup`) verbatim via [`Papers.arxiv_2603_25307.rightNest`](Papers/arxiv_2603_25307/CarrylessPairing.lean) and [`Papers.arxiv_2603_25307.rightNestWorstCaseDigits_isTheta`](Papers/arxiv_2603_25307/CarrylessPairing.lean).
