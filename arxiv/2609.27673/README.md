# A Converse to the Erdős–Fuchs Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Quan-Hui Yang and Lilu Zhao, *A converse to the Erdős-Fuchs theorem*
(`arXiv:2609.27673`).

## Source & Attribution

- **Title**: *A converse to the Erdős-Fuchs theorem*
- **Author(s)**: Quan-Hui Yang, Lilu Zhao
- **Copyright**: Copyright © 2026 Quan-Hui Yang, Lilu Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27673v1 (`arXiv:2609.27673v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes every numbered definition, lemma, proposition, and theorem of
`arXiv:2609.27673` **in Lean with standard axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Theorem (`exists_infinite_sumRepCountUpTo_isBigO`)**: there exists an infinite subset
  `A ⊆ ℕ` whose cumulative sum-representation function
  `R_A(N) = #{(a, b) ∈ A × A : a + b ≤ N}` satisfies
  $$R_A(N) = \frac{\pi}{4} N + O\!\left(N^{1/4} \sqrt{\log N}\right)$$
  as $N \to \infty$.
- **Paired random construction (`canonicalProbMeasure`, `canonicalU`, `pairedVar`)**: independent
  uniform `(0, 1)` variables `(U_k)_{k ≥ 0}` constructed via `Measure.infinitePi` generate paired
  points `x_{2k} = 2k + U_k` and `x_{2k+1} = 2k + 2 - U_k` satisfying `x_{2k} + x_{2k+1} = 4k + 2`,
  causing second-order derivative cancellation in the bounded-differences estimate.
- **Concentration and Borel–Cantelli (`prob_pairSquareCount_sub_pi_mul_ge_le`,
  `ae_pairSquareCount_isBigO`)**: combines McDiarmid's bounded differences inequality with
  `∑_k c_k(N)^2 ≤ 4000 √N`, `|𝔼 S(N) - π N / 4| ≤ 4`, and Borel–Cantelli to conclude almost-sure
  asymptotics for `S(N) = #{(i, j) ∈ ℕ² : x_i² + x_j² ≤ N}`, transferred to `R_A(N)` via
  `a_j = ⌊x_j²⌋`.

Two minor typographical/numerical discrepancies in the source preprint (the omitted `"not"` in the
second part of Lemma 3.2, and an intermediate `[0, 3√R]` range bound in the
proof of Lemma 3.3 where the sharp range is `[0, 2√(6R)] ⊆ [0, 6√R]`) are
documented in [Formalization Notes](#formalization-notes) and disproved on concrete intended-domain witnesses in
`ErrataCounterexamples.lean`.

## Section-to-Module Mapping

| Source Section / Statement | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §1, eq. (1.1) (`R_A(N)`) | `Preliminaries.lean` | `repCount`, `sumRepCountUpTo`, `sumRepCountUpTo_eq_ncard`, `sumRepCountUpTo_range_eq_ncard` |
| §2, Lemma 2.1 | `Preliminaries.lean` | `bounded_differences_inequality` |
| §2, eq. (2.1) (`S(N)`) | `Preliminaries.lean` | `pairedSeq`, `pairedVar`, `canonicalProbMeasure`, `canonicalU`, `pairSquareCount` |
| §2, Lemma 2.2 | `Preliminaries.lean` | `quarterDisk`, `quarterDisk_volume_real`, `expectation_pairSquareCount_sub_le` |
| §3, Lemma 3.1 | `BoundedDifferencesEst.lean` | `exclPairCount`, `exclPairCount_sub_le` |
| §3, eq. (3.2) (`G_{k,N}`), Lemma 3.2 | `BoundedDifferencesEst.lean` | `circHeight`, `pairHeightSum`, `oscillationOnUnitOpen`, `pairSquareCount_sub_le_of_eq_ne`, `pairSquareCount_eq_of_eq_ne_of_le` |
| §3, Lemma 3.3 | `BoundedDifferencesEst.lean` | `oscillationOnUnitOpen_pairHeightSum_le_of_le`, `oscillationOnUnitOpen_pairHeightSum_le_of_mem` |
| §3, Lemma 3.4 | `BoundedDifferencesEst.lean` | `coordDiffBound`, `coordSumSqConst`, `pairSquareCount_sub_le_coordDiffBound`, `sum_coordDiffBound_sq_le`, `tsum_coordDiffBound_sq_le` |
| §4, Lemma 4.1 | `MainTheorem.lean` | `prob_pairSquareCount_sub_pi_mul_ge_le` |
| §4, Proposition 4.2 | `MainTheorem.lean` | `ae_pairSquareCount_isBigO_nat`, `ae_pairSquareCount_isBigO` |
| §1 / §4, Theorem 1.1 | `MainTheorem.lean` | `exists_infinite_sumRepCountUpTo_isBigO` |
| Source discrepancy witnesses | `ErrataCounterexamples.lean` | `counterexample_lem_coordinatechange_witness`, `not_literal_lem_coordinatechange`, `counterexample_lem_oscillation_range`, `not_pairHeightSum_le_three_sqrt_sqrt`, `pairHeightSum_mem_Icc_two_sqrt_six` |

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2609.27673`)

This note records two minor discrepancies between the literal compiled text of Quan-Hui Yang and
Lilu Zhao, *A converse to the Erdős-Fuchs theorem* (`arXiv:2609.27673`, source file
`YangZhao-ruzsa-erdos-fuchs.tex`), and the formally verified
statements in `Papers/arxiv-2609.27673/`. Neither issue affects the proof or validity of the main
theorem (Theorem 1.1).

### 1. Omitted negation in Lemma 3.2

- **Source location**: `YangZhao-ruzsa-erdos-fuchs.tex`, Lemma 3.2,
  statement lines 271–272 and proof lines 301–302 (`arXiv:2609.27673`).
- **Discrepancy**: The compiled preprint literally states:
  > "If $2k \ge \sqrt{N}$, then changing $U_k$ does change $S(N)$."
  
  and repeats `"Thus, changing $U_k$ does change $S(N)$"` at the end of the proof, omitting the word
  `"not"`. As the preceding sentence of the proof explains (`"If $2k \ge \sqrt{N}$, then $S(N)$ is
  independent of $U_k$"`), any pair `(i, j)` with `i ∈ {2k, 2k+1}` or `j ∈ {2k, 2k+1}` satisfies
  `x_i > 2k ≥ √N` or `x_j > 2k ≥ √N`, so `x_i² + x_j² > N` and changing `U_k` leaves `S(N)`
  invariant.
- **Formal counterexample and repair**:
  - Witness (`counterexample_lem_coordinatechange_witness`, `not_literal_lem_coordinatechange` in
    `ErrataCounterexamples.lean`): taking `N = 1`, `k = 1`, `u = fun _ ↦ 1 / 4`, and
    `u' = Function.update u 1 (3 / 4)` gives `u l, u' l ∈ (0, 1)` for all `l`, `u l = u' l` for
    `l ≠ 1`, `u 1 ≠ u' 1`, and `2 · 1 ≥ √1`, yet
    `pairSquareCount (pairedSeq u) 1 = pairSquareCount (pairedSeq u') 1`.
  - Repaired statement (`pairSquareCount_eq_of_eq_ne_of_le` in `BoundedDifferencesEst.lean`): proves
    `pairSquareCount (pairedSeq u) N = pairSquareCount (pairedSeq u') N` whenever `0 ≤ N` and
    `√N ≤ 2k`.

### 2. Intermediate range bound `[0, 3√R]` in the proof of Lemma 3.3

- **Source location**: `YangZhao-ruzsa-erdos-fuchs.tex`, proof of Lemma 3.3,
  line 354 (`arXiv:2609.27673`).
- **Discrepancy**: Assuming `R = √N > 3` and `R - 3 < 2k < R`, the proof establishes
  `0 ≤ f_N(x) ≤ √(R² - (R - 3)²) ≤ √(6R) ≤ 3√R` for `x ∈ {2k + u, 2k + 2 - u}` and then writes:
  > "Thus $G_{k,N}$ takes values in $[0, 3\sqrt{R}]$, proving (3.5)."
  
  Because `G_{k,N}(u) = f_N(2k + u) + f_N(2k + 2 - u)` is the sum of two values of `f_N`, each
  bounded by `√(6R) ≤ 3√R`, the sum can exceed `3√R = 3 N^{1/4}` (though it stays within
  `[0, 2√(6R)] ⊆ [0, 6√R]`). The stated inequality `(3.5)` of Lemma 3.3,
  `Δ_{G_{k,N}} ≤ 6 N^{1/4}`, remains completely true because `G_{k,N}(u) ∈ [0, 6√R]`.
- **Formal counterexample and repair**:
  - Witness (`counterexample_lem_oscillation_range`, `not_pairHeightSum_le_three_sqrt_sqrt` in
    `ErrataCounterexamples.lean`): taking `N = 24`, `k = 1`, and `u = 1 / 10` satisfies
    `R = √24 > 3`, `√24 - 3 < 2 < √24`, and `u ∈ (0, 1)`, while
    `pairHeightSum 1 24 (1 / 10) = √(24 - 2.1²) + √(24 - 3.9²) > 4.4 + 2.9 = 7.3 > 3 · 24^{1/4}`.
  - Repaired bound (`pairHeightSum_mem_Icc_two_sqrt_six` in `ErrataCounterexamples.lean` and
    `oscillationOnUnitOpen_pairHeightSum_le_of_mem` in `BoundedDifferencesEst.lean`): proves
    `G_{k,N}(u) ∈ [0, 2√(6R)] ⊆ [0, 6√R]` and `Δ_{G_{k,N}} ≤ 6 N^{1/4}`.
