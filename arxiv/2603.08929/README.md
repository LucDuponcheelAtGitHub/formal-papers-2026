# Formalization of `bsort` (`arXiv:2603.08929`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the algorithms, correctness proofs, and complexity analysis in
Benjamín Guzmán, *"bsort: A theoretically efficient non-comparison-based sorting algorithm for
integer and floating-point numbers"* (`arXiv:2603.08929`).

## Source & Attribution

- **Title**: *bsort: A theoretically efficient non-comparison-based sorting algorithm for integer and floating-point numbers*
- **Author(s)**: Benjamín Guzmán
- **Copyright**: Copyright © 2026 Benjamín Guzmán (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08929 (`arXiv:2603.08929v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all five algorithms, all five numbered theorems, the Section 3 mixed-sign
failure proof, the IEEE-754 special-value ordering properties, the worked tracing examples
(Figures 1, 2, and 4), and the two analytical comparison-ratio limits from Section 4.2
(`main.tex:973`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Three subtle statement/pseudocode discrepancies in `arXiv:2603.08929` (Algorithm 4's missing
direction inversion on the negative partition, the normalization requirement in Theorem 3, and
empty/singleton partition pruning in Theorem 4) are documented below under
[Formalization Notes](#formalization-notes), each accompanied by a compiling counterexample to
the literal source statement and a proof of the sharp repaired version.

The C++ hardware benchmark measurements and performance-counter plots in Section 4.2
(`main.tex:858-1017`, Figures 5–9 and Tables 1–2) are empirical experiments outside formalization
scope.

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_08929/SinglePass.lean` | Algorithm 1 (`singlePassBSort`): in-place two-pointer bitwise partitioning, slice permutation, boundary preservation, and single-bit invariants. |
| `Papers/arxiv_2603_08929/BinaryQuickSort.lean` | Algorithm 2 (`binaryQuickSort`), early-exit `binaryQuickSortPruned`, Section 3 mixed-sign failure proof, Algorithm 3 (`bsortSigned`), and Figures 1–2 examples. |
| `Papers/arxiv_2603_08929/FloatTheory.lean` | Theorem 1 (`theorem:rational-to-integer`), Theorem 2 (`theorem:order-necessity`), unnormalized Theorem 1 counterexamples, and normalized base-`b` sufficiency. |
| `Papers/arxiv_2603_08929/IEEE754.lean` | IEEE-754 binary semantics and `totalOrder`, Algorithm 5 (`bsortF`), literal vs. repaired Algorithm 4 (`bsortFloatLiteral` / `bsortFloat`), Theorem 3, special values, and Figure 4. |
| `Papers/arxiv_2603_08929/Complexity.lean` | Operational cost and stack-depth model (`ExecCost`), exact unpruned call count (`2^w - 1`), Theorem 4 (`O(nw)` time), Theorem 5 (`O(w)` auxiliary space), and Section 4.2 limits. |
| `Papers/arxiv_2603_08929.lean` | Root module re-exporting all five submodules. |

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_08929.*`) |
| :--- | :--- |
| Algorithm 1 (`alg:single-pass-bsort`, L181–230) | `singlePassBSort`, `singlePassBSort_size`, `singlePassBSort_bounds`, `singlePassBSort_outside`, `singlePassBSort_perm`, `singlePassBSort_partition_bit` |
| Algorithm 2 (`alg:binary-quicksort`, L232–256) | `binaryQuickSort`, `binaryQuickSort_unfold`, `bsortUnsigned_correct`, `binaryQuickSort_equally_signed_correct` |
| Section 3 mixed-sign proof (L262–274) | `binaryQuickSort_fails_mixed_sign` |
| Algorithm 3 (`alg:bsort-signed`, L284–308) | `bsortSigned`, `bsortSigned_correct` |
| Figures 1–2 examples (L85, L315) | `fig1_binaryQuickSort_example`, `fig2_bsortSigned_example` |
| Theorem 1 (`theorem:rational-to-integer`, L466–487) | `HasFiniteBaseRep`, `theorem_rational_to_integer`, `theorem_rational_to_integer_examples` |
| Theorem 2 (`theorem:order-necessity`, L509–532) | `theorem_order_necessity`, `theorem_order_necessity_paper_witnesses` |
| Theorem 3 (`theorem:correctness-float`, L534–568) | `canonicalFloatLe_toRat_le`, `bsortFloat_correct`, `bsortFloat_correct_finite` (see Formalization Notes) |
| Algorithms 4–5 (`alg:bsort-float`, `alg:bsort-f`, L574–642) | `bsortF`, `bsortF_eq_binaryQuickSort`, `bsortFloatLiteral`, `bsortFloat` (see Formalization Notes) |
| Section 3.3 IEEE-754 & special values (L644–694) | `ieeeDecode`, `ieeeTotalLe`, `ieeeTotalLe_iff_signMagBitOrder`, `ieee754_special_values_order`, `fig4_bsortFloat_example` |
| Theorem 4 (`theorem:bsort-runtime`, L820–839) | `bsortSignedCost_literal_exact`, `bsortSignedPrunedCost_bounds`, `bsortFloatPrunedCost_bounds`, `theorem_bsort_runtime_isBigO`, `theorem_bsort_runtime_fixed_word_isBigO`, `theorem_bsortFloat_runtime_isBigO` (see Formalization Notes) |
| Theorem 5 (`theorem:bsort-space`, L842–856) | `theorem_bsort_space_isBigO`, `theorem_bsort_literal_space_isBigO` |
| Section 4.2 comparison limits (L973) | `tendsto_bsort_div_nlogn_atTop`, `tendsto_bsort_div_nlogn_word_zero` |

## Formalization Notes

Three statement/pseudocode discrepancies in `arXiv:2603.08929` were identified and addressed by
formalizing both a compiling counterexample to the literal formulation and a proof of the sharp
repaired statement:

1. **Algorithm 4 (`alg:bsort-float`, `main.tex:595,597`) — direction inversion on the negative
   partition.** The paper's prose (`main.tex:503-504, 564`) and Figure 4 (`main.tex:696-814`)
   specify that the sort direction for the exponent and mantissa passes must be inverted on the
   negative partition relative to the positive partition. In the pseudocode of Algorithm 4
   (`main.tex:595, 597`), however, both calls pass `asc` unchanged (`bsortF(a, m', 0, k, asc)`
   and `bsortF(a, m', k, |a|, asc)`).
   - *Counterexamples:* `Papers.arxiv_2603_08929.bsortFloatLiteral_fails_paper_example` shows
     that on the paper's own 6-bit IEEE-754 example `[1.75, 1.25, -2.5, -∞]` (`main.tex:694`)
     with `asc = true`, `bsortFloatLiteral` outputs `[-2.5, -∞, 1.25, 1.75]`. More generally,
     `Papers.arxiv_2603_08929.bsortFloatLiteral_fails_general` shows that for every IEEE-754
     format with `we ≥ 2, wm ≥ 1` and both `asc = true` and `asc = false`, `bsortFloatLiteral`
     leaves pairs of finite negative normal floats unsorted.
   - *Repair:* Passing `false` on `[0, k)` and `true` on `[k, |a|)` (equivalently `¬asc` on the
     negative partition and `asc` on the non-negative partition) yields
     `Papers.arxiv_2603_08929.bsortFloat`, proved correct across all formats `we ≥ 1, wm : ℕ`
     in `Papers.arxiv_2603_08929.bsortFloat_correct` (and `bsortFloat_correct_finite` for
     exact `ℚ` order on finite arrays), matching Figure 4 in `fig4_bsortFloat_example`.

2. **Theorem 3 (`theorem:correctness-float`, `main.tex:534-537`) — normalization hypothesis.**
   Theorem 3 states that hierarchical `(sign, exponent, mantissa)` sorting sorts numbers adhering
   to the unnormalized representation `x = s · m · b^p` (`m ∈ ℕ`, `p ∈ ℤ≤0`) of Theorem 1
   (`main.tex:468-472`). Without normalizing the mantissa range (and fixing zero at the minimum
   exponent), a larger rational value can have a strictly smaller exponent `p`:
   - *Counterexamples:* `Papers.arxiv_2603_08929.theorem_correctness_float_unnormalized_zero_half_counterexample`
     uses the paper's own representations `0.0 = 1 · 0 · 2^0` and `0.5 = 1 · 1 · 2^(-1)`
     (`main.tex:518`), where canonical `(sign, exp, mant)` order strictly places `0.5` before
     `0.0`. For any integer base `b > 1`,
     `Papers.arxiv_2603_08929.theorem_correctness_float_unnormalized_counterexample` shows the
     same failure on strictly positive minimal-fraction representations `1 = 1 · 1 · b^0` and
     `1 + 1/b = 1 · (b + 1) · b^(-1)`.
   - *Repair:* Adding fixed-precision normalization (`IsNormalizedRep b d eMin`, witnessed
     inhabited by `isNormalizedRep_nonempty`) restores exact monotonicity of canonical
     `sign → exponent → mantissa` order (`Papers.arxiv_2603_08929.canonicalFloatLe_toRat_le`
     and `canonicalFloatLt_of_toRat_lt`), and the IEEE-754 biased binary format (including
     subnormals, `±0`, `±∞`, and `±NaN`) is sorted completely by `bsortFloat_correct`.

3. **Theorem 4 (`theorem:bsort-runtime`, `main.tex:820-839`) and Algorithms 2 & 5
   (`main.tex:237-254, 609-640`) — empty/singleton partition pruning.** The proof of Theorem 4
   (`main.tex:828-835`) counts element inspections across the `w` bit levels, which indeed totals
   exactly `n · w` even for the literal unpruned pseudocode
   (`Papers.arxiv_2603_08929.bsortSignedCost_literal_exact`). Because Algorithms 2 and 5 omit
   an early-return base case when a sub-partition has `≤ 1` elements, however, the literal
   recursion tree invokes `2^w - 1` recursive calls regardless of `n`:
   - *Counterexample:* `Papers.arxiv_2603_08929.bsortSignedCost_literal_not_bigO_nw` proves
     that for every constant `C : ℕ`, there exist `w ≥ 1` and a 1-element array whose literal
     call count `2^w - 1` exceeds `C · n · w`.
   - *Repair:* Adding the standard early-return guard `pe ≤ ps + 1` leaves the output array
     extensionally identical (`binaryQuickSortPruned_eq_binaryQuickSort`,
     `bsortSignedPruned_eq_bsortSigned`, `bsortFloatPruned_eq_bsortFloat`) while bounding total
     primitive operations (calls + inspections + swaps) by `3 n w + 1`
     (`bsortSignedPrunedCost_bounds`, `bsortFloatPrunedCost_bounds`,
     `theorem_bsort_runtime_isBigO`, `theorem_bsort_runtime_fixed_word_isBigO`,
     `theorem_bsortFloat_runtime_isBigO`). Peak stack depth remains bounded by `w` for both
     literal and pruned variants (`theorem_bsort_space_isBigO`,
     `theorem_bsort_literal_space_isBigO`).
