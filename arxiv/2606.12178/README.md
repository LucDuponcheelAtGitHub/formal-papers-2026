# Formalization of `arXiv:2606.12178`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Section 1, `Theorem~\ref{theoremCKR}` (`eng_main.tex`, lines 82–92)

#### Summary of Discrepancy

In Section 1 of `arXiv:2606.12178` (`eng_main.tex`, lines 82–92),
`Theorem~\ref{theoremCKR}` is quoted from D. Cherkashin, A. Kulikov, and A. M. Raigorodskii
(*"On the chromatic numbers of small-dimensional Euclidean spaces"*, *Discrete Appl. Math.* 243,
2018, pp. 125–131) with the pairwise inner-product hypothesis `(v₁, v₂) ≠ 0`:

> Let $n$ be a positive integer. Define $c(n) = 0$ if $n \equiv 0$, $1$ if $n \equiv 1$, and $2$ if
> $n \equiv 2$ or $3 \pmod 4$. Let $\mathcal{V} \subset \{0, \pm 1\}^n$ be a set such that
> $(v, v) = 3$ for every $v \in \mathcal{V}$, and $(v_1, v_2) \neq 0$ for any two distinct vectors
> $v_1, v_2 \in \mathcal{V}$. Then $|\mathcal{V}| \leqslant \max\{6n - 28, 4n - 4c(n)\}$.

Under the literal condition `(v₁, v₂) ≠ 0`, this upper bound does not hold in general. As
indicated by the subsequent comparison on line 94 ("Theorem~\ref{theoremCKR} is analogous to a
simpler theorem of Nagy for vectors in $\{0,1\}^n$ with inner product $1$ forbidden") and by the
cited Cherkashin–Kulikov–Raigorodskii (2018) paper, the intended forbidden inner product is
`(v₁, v₂) ≠ 1` rather than `(v₁, v₂) ≠ 0`.

#### Formal Counterexamples and Small-Dimension Verification

Using the canonical definitions `Combinatorics.ckrBound n = max (6n - 28) (4n - 4c(n))`
(`Combinatorics.ckrOffset`) and `Combinatorics.IsTernaryForbiddenDot` from
[`PaperLib/Combinatorics/SetFamily/CherkashinKulikovRaigorodskii.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SetFamily/CherkashinKulikovRaigorodskii.lean),
[`Papers/arxiv_2606_12178/Errata.lean`](Papers/arxiv_2606_12178/Errata.lean) and that `PaperLib` module prove under
standard Lean axioms:

1. **Counterexample at `n = 3` (`not_ckrZeroBound_three`)**:
   The full hypercube `ckrZeroCounterexampleThree = {-1, 1}^3` satisfies
   `Combinatorics.IsTernaryForbiddenDot 3 {0}` (`isTernaryForbiddenDot_ckrZeroCounterexampleThree`,
   since every dot product of two vectors in `{-1, 1}^3` is odd and therefore nonzero) and has
   cardinality `8` (`card_ckrZeroCounterexampleThree`), strictly exceeding
   `Combinatorics.ckrBound 3 = 4`.

2. **Infinite family of counterexamples for all `n ≥ 10` (`not_ckrZeroBound_of_ten_le`)**:
   For every `n ≥ 1`, the family `ckrZeroCounterexampleFamily n = {e₀ + eᵢ + eⱼ : 0 < i < j < n}`
   satisfies `Combinatorics.IsTernaryForbiddenDot 3 {0}`
   (`isTernaryForbiddenDot_ckrZeroCounterexampleFamily`, since all vectors are ternary of squared
   norm `3` and share coordinate `0` with value `+1`, giving pairwise dot product `≥ 1 ≠ 0`) and
   has cardinality `(n - 1).choose 2` (`card_ckrZeroCounterexampleFamily`). For every `n ≥ 10`,
   `(n - 1).choose 2 > Combinatorics.ckrBound n` (e.g. `36 > 32` at `n = 10`).

3. **Small-dimension verification under the intended `(v₁, v₂) ≠ 1` condition**:
   For `Combinatorics.IsTernaryForbiddenDot 3 {1}` (`(v₁, v₂) ≠ 1`),
   `Combinatorics.card_le_ckrBound_of_le_four` proves `(V.card : ℤ) ≤ Combinatorics.ckrBound n`
   unconditionally under standard Lean axioms for all `1 ≤ n ≤ 4`, and
   `Combinatorics.exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen` constructs an explicit
   `16`-vector family at `n = 4` attaining equality `16 = Combinatorics.ckrBound 4`.

4. **Full repaired `Theorem~\ref{theoremCKR}` for all `n ≥ 1` (`Combinatorics.card_le_ckrBound_fin`)**:
   Under the intended `(v₁, v₂) ≠ 1` condition (`Combinatorics.IsTernaryForbiddenDot 3 {1}`),
   `Combinatorics.card_le_ckrBound_fin` establishes `(V.card : ℤ) ≤ Combinatorics.ckrBound n` for
   every `n ≥ 1`, proved via the allowlisted peer-reviewed `PaperLib` `megatheorem`
   `Combinatorics.cherkashin_kulikov_raigorodskii_card_le` (`Cherkashin–Kulikov–Raigorodskii`,
   *Discrete Appl. Math.* 243, 2018, Theorem 1).

#### Impact on the Main Formalization

`Theorem~\ref{theoremCKR}` is external historical background mentioned only in Section 1; it is
never used in any definition, lemma, or proof in Sections 2–4 or in `Theorem~\ref{bigtheorem}`.
All original results of `arXiv:2606.12178` stand unaltered.

## Source & Attribution

- **Title**: *On the maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products*
- **Author(s)**: Ilya Lobatskii, Yakov Shubin
- **Copyright**: Copyright © 2026 Ilya Lobatskii, Yakov Shubin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.12178 (`arXiv:2606.12178v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This Lean 4 formalization covers the entire mathematical argument of Ilya Lobatskii and Yakov
Shubin, *"On the maximum number of vectors in $\{0,\pm1\}^n$ with forbidden inner products"*
(`arXiv:2606.12178`, `eng_main.tex`):

- **Original results (Sections 2–4 and `Theorem~\ref{bigtheorem}`)**: All definitions, extremal
  constructions, intermediate claims and lemmas, and the main theorem (`bigtheorem`, showing that
  for all `n ≥ 310` the maximum cardinality of a suitable family `M ⊂ {0, ±1}^n` with `(m, m) = 4`
  and distinct pairwise inner products in `{-4, -3, -2, -1, 0, 3}` is `8n - 48`) are proved
  **unconditionally under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
  Explicit dimension thresholds proved in Lean are `n > 6` for the lower-bound construction
  (`extremalSet n`) and `n > 309` (`n₀ = 310`) for the upper bound.
- **Cited historical context (`Theorem~\ref{theoremCKR}` in Section 1)**: Section 1 cites a theorem
  of Cherkashin, Kulikov, and Raigorodskii (*Discrete Appl. Math.* 243, 2018, pp. 125–131) as
  historical motivation for the snake method; it is not invoked anywhere in Sections 2–4. As
  printed in `eng_main.tex`, its forbidden inner-product condition `(v₁, v₂) ≠ 0` is a statement
  discrepancy for `(v₁, v₂) ≠ 1`. `## Formalization Notes` and `Errata.lean` document explicit
  counterexamples for the printed `(v₁, v₂) ≠ 0` formulation (`n = 3` and every `n ≥ 10`) on
  canonical `Combinatorics.IsTernaryForbiddenDot` and `Combinatorics.ckrBound`
  (`PaperLib.Combinatorics.SetFamily.CherkashinKulikovRaigorodskii`). That `PaperLib` module
  also proves the `1 ≤ n ≤ 4` cases (`Combinatorics.card_le_ckrBound_of_le_four`, with tightness
  at `n = 4` via `Combinatorics.exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen`) of the
  intended `(v₁, v₂) ≠ 1` bound unconditionally under standard Lean axioms, and proves the full
  `n ≥ 1` amended statement (`Combinatorics.card_le_ckrBound_fin`) via the allowlisted
  peer-reviewed `megatheorem` `Combinatorics.cherkashin_kulikov_raigorodskii_card_le`.

## Modules

All declarations live in `namespace Papers.arxiv_2606_12178` and are re-exported by
[`Papers/arxiv_2606_12178.lean`](Papers/arxiv_2606_12178/).

| Module | Contents |
|:--- |:--- |
| [`TernaryVectors.lean`](Papers/arxiv_2606_12178/TernaryVectors.lean) | Position-set API for `Combinatorics.IsTernarySeq`, `vecSupp`, `positions`, `posSet`, `familyPosSet`, `vecOfPositions`, `HasNoOpposite` |
| [`Defs.lean`](Papers/arxiv_2606_12178/Defs.lean) | `IsSuitable`, `classOf`, `quotClasses`, `IsSnake`, `snakeHead`, `IsFiveCluster`, `AreCompatibleSnakes`, `IsSerpentarium`, Claim `prop42` |
| [`ExtremalExample.lean`](Papers/arxiv_2606_12178/ExtremalExample.lean) | Section 3 Hadamard-head extremal family `extremalSet n` (`8n - 48` for `n > 6`) and two disjoint serpentaria for `n ≥ 10` |
| [`Errata.lean`](Papers/arxiv_2606_12178/Errata.lean) | Disproofs of `(v₁, v₂) ≠ 0` (`n = 3`, `n ≥ 10`) on `Combinatorics.IsTernaryForbiddenDot` and `Combinatorics.ckrBound` |
| [`EquivClasses.lean`](Papers/arxiv_2606_12178/EquivClasses.lean) | Section 4.1 class trichotomy (`lem22`), `snakeClasses`/`fiveClusterClasses`/`singleClasses`, head injectivity, `cla23` |
| [`PositionBounds.lean`](Papers/arxiv_2606_12178/PositionBounds.lean) | Section 4.2 position usage `posUsage`, double counting `\eqref{dc}`, `lem31`, `lemheads`, `cla33`, `lemsuphead` |
| [`Serpentaria.lean`](Papers/arxiv_2606_12178/Serpentaria.lean) | Section 4.3 class count `< 30` (`mainlem`) and Section 4.4 construction of two disjoint serpentaria for `n > 309` (`thm3`) |
| [`MainTheorem.lean`](Papers/arxiv_2606_12178/MainTheorem.lean) | Section 4.5 `lemserp`, `lemserpent`, `\eqref{eq4}`–`\eqref{eq5}`, `isSuitable_iff_forbid_one_two`, and `bigtheorem` |

## Statement Correspondence

| Source item (`eng_main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Section 1 `Theorem~\ref{theoremCKR}` (lines 82–92) | `Combinatorics.IsTernaryForbiddenDot`, `Combinatorics.ckrOffset`, `Combinatorics.ckrBound`, `isTernaryForbiddenDot_ckrZeroCounterexampleThree`, `isTernaryForbiddenDot_ckrZeroCounterexampleFamily`, `not_ckrZeroBound_three`, `not_ckrZeroBound_of_ten_le`, `Combinatorics.card_le_ckrBound_of_le_four`, `Combinatorics.exists_ternaryForbiddenDot_three_one_four_card_eq_sixteen`, `Combinatorics.card_le_ckrBound_fin` | Discrepancy documented; `(v₁, v₂) ≠ 0` refuted; `(v₁, v₂) ≠ 1` proved unconditionally (`1 ≤ n ≤ 4`) and for all `n ≥ 1` via `Combinatorics.cherkashin_kulikov_raigorodskii_card_le` |
| Section 1 forbidden `{1, 2}` characterization (line 96) | `isSuitable_iff_forbid_one_two` | Proved |
| Section 1 `Theorem~\ref{bigtheorem}` (lines 102–104) | `bigtheorem`, `bigtheorem_upper_bound`, `isGreatest_card_isSuitable`, `sSup_card_isSuitable_eq` | Proved (`n₀ = 310`) |
| Section 2 `\supp`, `P_n`, `p(v)`, `p(F)`, `u(P')` (lines 112–125) | `vecSupp`, `positions`, `posSet`, `familyPosSet`, `vecOfPositions` | Defined + full API |
| Section 2 `~`, `M / ~`, snake, 5-cluster, compatible snakes, serpentarium (lines 126–159) | `IsSuitable`, `classOf`, `quotClasses`, `IsSnake`, `snakeHead`, `IsFiveCluster`, `AreCompatibleSnakes`, `IsSerpentarium` | Defined + full API |
| Section 2 Claim `prop42` (lines 145–151) | `snake_nonmember_dot_le_zero` | Proved |
| Section 3 extremal construction `M` (lines 161–194) | `hadamardMatrix1`, `hadamardMatrix2`, `tailPositions`, `extremalSet`, `isSuitable_extremalSet`, `card_extremalSet`, `extremalSet_exists_two_disjoint_serpentaria` | Proved |
| Section 4.1 Lemma `lem22` (lines 201–216) | `quotClass_classification`, `lem22_trichotomy` | Proved |
| Section 4.1 class partition `k + l + m` (line 219) | `snakeClasses`, `fiveClusterClasses`, `singleClasses`, `singleVectors`, `card_quotClasses_eq_split`, `sum_quotClasses_eq_split` | Proved |
| Section 4.1 Claim `cla23` (lines 223–231) | `card_familyPosSet_of_card_eq_one`, `card_familyPosSet_of_isSnake`, `card_familyPosSet_of_isFiveCluster`, `card_le_card_familyPosSet` | Proved |
| Section 4.2 `f(a)` and `\eqref{dc}` (lines 235–241) | `posUsage`, `sum_posUsage_eq_sum_card_familyPosSet`, `sum_posUsage_int_eq_sum_card_familyPosSet` | Proved |
| Section 4.2 Lemma `lem31` (lines 245–262) | `posUsage_le_four`, `sum_sub_eq_zero_of_posUsage_eq_four` | Proved |
| Section 4.2 Lemma `lemheads` (lines 266–275) | `posUsage_le_three_of_two_in_class` | Proved |
| Section 4.2 Claim `cla33` (lines 279–285) | `posUsage_le_three_of_mem_fiveCluster` | Proved |
| Section 4.2 Lemma `lemsuphead` (lines 287–299) | `posUsage_le_three_of_mem_snakeHead`, `posUsage_eq_two_of_compatible_snakes` | Proved |
| Section 4.3 Lemma `mainlem` (lines 305–329) | `card_quotClasses_lt_thirty` | Proved |
| Section 4.4 Lemma `thm3` (lines 337–373) | `exists_pos_mem_goodPositions_posUsage_four`, `exists_two_disjoint_serpentaria`, `exists_two_disjoint_serpentaria_eventually` | Proved (`n > 309`) |
| Section 4.5 Lemma `lemserp` (lines 377–413) | `serpentarium_head_dot_eq_neg_one`, `serpentarium_card_head_pos_eq_neg`, `serpentarium_nonmember_dot_eq_zero`, `serpentarium_other_snake_head_dot_eq_zero` | Proved |
| Section 4.5 Lemma `lemserpent` (lines 430–456) | `headOncePositions`, `headMultPositions`, `posUsage_le_three_of_mem_headOncePositions`, `posUsage_eq_two_of_mem_headMultPositions`, `card_heads_eq_two_of_mem_headMultPositions` | Proved |
| Section 4.5 `\eqref{eq4}`, line 458, `\eqref{eq5}` (lines 415–469) | `card_add_twentyFour_le_sum_posUsage`, `card_headOnce_add_two_mul_card_headMult`, `sum_posUsage_le_eight_mul_sub_twentyFour`, `card_le_eight_mul_sub_fortyEight` | Proved |
