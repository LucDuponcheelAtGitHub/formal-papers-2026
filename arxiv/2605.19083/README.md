# Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation (`arXiv:2605.19083v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven J. Miller, Dimitrios Nikolakopoulos, and Anitha Srinivasan,
*"Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation"* (`arXiv:2605.19083v2`,
2026-05-27 preprint release), proved under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`) with zero `sorry` and zero custom axioms.

## Formalization Notes

Formalization notes comparing the compiled source
`FibNumbVietaJumpRatDiophEq_MNS_v10.tex` (`arXiv:2605.19083v2`,
2026-05-27 preprint release) with the Lean 4 formalization under `Papers.arxiv_2605_19083`.

### 1. Converse Clause of Theorem 1.1 (Section 1, lines 156–157)

- **Source statement**: Theorem 1.1 states: *"Any solution $(a, \, b)$ with distinct coordinates
  comes from a solution with minimal coordinate sum through a finite sequence of Vieta jumps and
  flips. Conversely, any such sequence starting from a solution with minimal coordinate sum
  produces solutions with distinct coordinates."*
- **Note**: Because both coordinate flipping `(a, b) ↦ (b, a)` and Vieta jumping
  `(a, b) ↦ (k * b - 1 - a, b)` or `(a, k * a - 1 - b)` are involutions on the solution set
  `ratRecipSumSet k`, an unrestricted non-empty finite sequence of Vieta jumps and flips starting
  from a solution with minimal coordinate sum can return to that diagonal solution (whose
  coordinates are equal):
  - For `k = 3`, starting from `(2, 2)`, the two-step Vieta-jump sequence
    `(2, 2) ↦ (3, 2) ↦ (2, 2)` (or the flip `(2, 2) ↦ (2, 2)`) reaches `(2, 2) ∈ ratRecipSumSet 3`
    with equal coordinates `2 = 2`.
  - For `k = 4`, starting from `(1, 1)`, the two-step Vieta-jump sequence
    `(1, 1) ↦ (2, 1) ↦ (1, 1)` (or the flip `(1, 1) ↦ (1, 1)`) reaches `(1, 1) ∈ ratRecipSumSet 4`
    with equal coordinates `1 = 1`.
- **Lean counterexamples**:
  - `Papers.arxiv_2605_19083.exists_transGen_isVietaFlipStep_diag_three` (`Defs.lean`)
  - `Papers.arxiv_2605_19083.exists_transGen_isVietaFlipStep_diag_four` (`Defs.lean`)
- **Amended formalization**: Restricting Vieta jumps to ascending steps (`IsAscendingVietaJump`,
  jumping on the smaller or equal coordinate as described in Remark 2.4, lines 330–352) ensures
  that any sequence `Relation.ReflTransGen (IsAscendingVietaFlipStep k) p₀ q` from a minimal
  coordinate-sum solution `p₀` stays in `ratRecipSumSet k` and, whenever `q ≠ p₀`, satisfies
  `p₀.1 + p₀.2 < q.1 + q.2` and `q.1 ≠ q.2`
  (`Papers.arxiv_2605_19083.mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep` in `Defs.lean`,
  incorporated into `Papers.arxiv_2605_19083.main_classification_theorem` in `Solutions.lean`).

### 2. Swapped Coordinates in Three-Variable Vieta-Jumping Example (`r = 4, k = 7`, Section 4.2, lines 981 and 983)

- **Source statement**: Example 4.3 considers the integer solution `(a, b, c) = (66, 48, 352)` of
  `(a + 4) / b + (b + 4) / c + (c + 4) / a = 7` and writes that applying Vieta jumping produces
  the non-integer triples
  `(2848 / 11, 48, 352)`, `(66, 39 / 4, 352)`, and `(66, 48, 1540 / 3)`.
- **Note**: While the first jump `(66, 48, 352) ↦ (2848 / 11, 48, 352)` is valid
  (`66 * (2848 / 11) = 48 * (352 + 4)`), the non-integral coordinates in the second and third
  jumps are swapped:
  - Jumping in the second coordinate gives `b' = 352 * (66 + 4) / 48 = 1540 / 3`, so the second
    triple is `(66, 1540 / 3, 352)`, whereas `(66, 39 / 4, 352)` does not satisfy the equation.
  - Jumping in the third coordinate gives `c' = 66 * (48 + 4) / 352 = 39 / 4`, so the third triple
    is `(66, 48, 39 / 4)`, whereas `(66, 48, 1540 / 3)` does not satisfy the equation.
- **Counterexample and formalization**:
  - Refutation: `Papers.arxiv_2605_19083.not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum`
    (`Generalizations.lean`)
  - Repaired jumps: `Papers.arxiv_2605_19083.vietaJumpThreeVar_four_seven_snd_and_thd_repaired`
    (`Generalizations.lean`)

## Source & Attribution

- **Title**: *Fibonacci Numbers and Vieta Jumping for a Rational Diophantine Equation*
- **Author(s)**: Steven J. Miller, Dimitrios Nikolakopoulos, Anitha Srinivasan
- **Copyright**: Copyright © 2026 Steven J. Miller, Dimitrios Nikolakopoulos, Anitha Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19083 (`arXiv:2605.19083v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all theorems, lemmas, propositions, examples, and open-problem definitions
  in Sections 1–4 of `FibNumbVietaJumpRatDiophEq_MNS_v10.tex`
  (`arXiv:2605.19083v2`, 2026-05-27 preprint release), including the classification of positive
  integer solutions to `(a + 1) / b + (b + 1) / a = k` (`Theorem 1.1`), the Fibonacci and Binet
  parametrizations for `k = 3` and `k = 4`, the normalized coordinate-sum theorem
  `(a + b) / gcd(a, b)^2 ∈ {1, 2, 3, 5}` (`Theorem 1.2`), the `r = 2` descent classification
  `k ∈ {3, 4, 6}`, the `r = 2` normalized-sum conjecture (`NormalizedSumTwoConjecture`, stated in
  Section 4.1 as an open problem and formalized here as an explicit `Prop` predicate — not assumed
  as a hypothesis in any theorem — together with attainment witnesses for `{1, 2, 3, 4, 5, 8}`),
  the three-variable rational Vieta-jumping failure at `r = 4, k = 7`, and the minimal coordinate
  sum `65` at `(7, 18, 40)` for `r = 2, k = 7`.
- **Axioms**: Every proved theorem in this directory depends only on standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`. Two
  minor statement discrepancies in `arXiv:2605.19083v2` are documented with Lean counterexamples and
  amended statements in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2605_19083.lean`](Papers/arxiv_2605_19083/): Umbrella module exporting all
  declarations under `namespace Papers.arxiv_2605_19083`.
- [`Defs.lean`](Papers/arxiv_2605_19083/Defs.lean): Solution set `ratRecipSumSet k`, coordinate flipping and Vieta-jumping
  involutions (`vietaJumpLeft`, `vietaJumpRight`), single-step relations (`IsVietaFlipStep`,
  `IsAscendingVietaFlipStep`), divisibility `(Int.gcd a b) ^ 2 ∣ (a + b)`, empty range `k ≤ 2`,
  diagonal classification (`diag_mem_ratRecipSumSet_iff`), minimal coordinate sums
  (`isMinCoordSumSol_three_iff`, `isMinCoordSumSol_four_iff`), Vieta descent
  (`exists_diag_reflTransGen_of_mem_ratRecipSumSet`,
  `exists_diag_transGen_of_mem_ratRecipSumSet_of_ne`), parameter classification `k ∈ {3, 4}`
  (`eq_three_or_eq_four_of_mem_ratRecipSumSet`), ascending generation
  (`mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep`), the `(6, 3)` example
  (`six_three_vieta_chain`), and diagonal return witnesses
  (`exists_transGen_isVietaFlipStep_diag_three`, `exists_transGen_isVietaFlipStep_diag_four`).
- [`Solutions.lean`](Papers/arxiv_2605_19083/Solutions.lean): Vieta sequences `vietaSeqThree` (OEIS A032908) and
  `vietaSeqFour` (OEIS A101879), Binet formulas (`coe_vietaSeqThree_eq_binet`,
  `coe_vietaSeqFour_eq_binet`), exact Fibonacci parametrization `a_n = F_{2n - 1} + 1`
  (`vietaSeqThree_eq_fib`, `exists_fib_of_mem_ratRecipSumSet_three_of_le`,
  `le_iff_exists_fib_of_mem_ratRecipSumSet_three`), complete characterizations
  `ratRecipSumSet_three_eq` and `ratRecipSumSet_four_eq`, and `main_classification_theorem`
  (Theorem 1.1).
- [`NormalizedValues.lean`](Papers/arxiv_2605_19083/NormalizedValues.lean): Rational and integer-quotient normalized
  coordinate sums (`normalizedSum`), Fibonacci–Lucas factorizations via `Nat.lucas`, consecutive
  GCD formulas for `k = 3` and `k = 4`, multiplicative recurrences `a_{n + 1} = d_n * d_{n + 1}`
  and `b_{n + 1} = d_n * d_{n + 1}`, `normalizedSum_and_intQuot_vietaSeqThree`,
  `normalizedSum_and_intQuot_vietaSeqFour`, `normalizedSum_theorem` (Theorem 1.2),
  `intQuot_normalizedSum_theorem`, and exact image characterizations (`normalizedSum_image_three`,
  `normalizedSum_image_four`, `normalizedSum_iUnion_image_eq`).
- [`Generalizations.lean`](Papers/arxiv_2605_19083/Generalizations.lean): Generalized equation `(a + r) / b + (b + r) / a = k`
  (`ratRecipSumGenSet`), empty range `k ≤ 2` (`two_lt_of_mem_ratRecipSumGenSet`), diagonal
  characterization, non-diagonal jump bound (`vietaJumpGenLeft_fst_bounds_of_gt`), `r = 2` descent
  classification `k ∈ {3, 4, 6}`, divisibility `(Int.gcd a b) ^ 2 ∣ 2 * (a + b)`,
  `NormalizedSumTwoConjecture` with concrete attainment examples, three-variable rational Vieta
  jumping (`ratRecipSumThreeVarIntSet`, `ratRecipSumThreeVarRatSet`), the `r = 4, k = 7` example
  (`vietaJumpThreeVar_four_seven_fst`, `not_mem_ratRecipSumThreeVarRatSet_four_seven_erratum`,
  `vietaJumpThreeVar_four_seven_snd_and_thd_repaired`), minimal sum `65` at `(7, 18, 40)` for
  `r = 2, k = 7` (`sixty_five_le_add_of_mem_ratRecipSumThreeVarIntSet_two_seven`), and the
  `m`-variable cyclic, polynomial, and symmetric open-problem solution sets.
- `## Formalization Notes`: Detailed mathematical notes, counterexamples, and amended statements
  for the two source discrepancies.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Eq. `(1.1)` & Vieta jumps | `Defs.lean` | `ratRecipSumSet`, `vietaJumpLeft`, `vietaJumpRight`, `IsVietaFlipStep` |
| §1 Eq. `(1.5)` | `Defs.lean`, `NormalizedValues.lean` | `gcd_sq_dvd_add_of_mem_ratRecipSumSet`, `normalizedSum` |
| §1 Theorem 1.1 | `Defs.lean`, `Solutions.lean` | `main_classification_theorem`, `mem_and_ne_of_reflTransGen_isAscendingVietaFlipStep` |
| §1 Theorem 1.2 | `NormalizedValues.lean` | `normalizedSum_theorem`, `intQuot_normalizedSum_theorem`, `normalizedSum_iUnion_image_eq` |
| §2 `k ≤ 2`, Lemma 2.1, Lemma 2.2 | `Defs.lean` | `two_lt_of_mem_ratRecipSumSet`, `diag_mem_ratRecipSumSet_iff`, `isMinCoordSumSol_three_iff`, `isMinCoordSumSol_four_iff` |
| §2 Theorem 2.3, Remark 2.4, Example 2.5 | `Defs.lean` | `exists_lt_coord_sum_of_mem_ratRecipSumSet_of_gt`, `exists_diag_transGen_of_mem_ratRecipSumSet_of_ne`, `eq_three_or_eq_four_of_mem_ratRecipSumSet`, `six_three_vieta_chain` |
| §2 Lemma 2.6, Theorem 2.7, Theorem 2.8 | `Solutions.lean` | `vietaSeqThree`, `coe_vietaSeqThree_eq_binet`, `vietaSeqThree_eq_fib`, `exists_fib_of_mem_ratRecipSumSet_three_of_le`, `ratRecipSumSet_three_eq`, `vietaSeqFour`, `coe_vietaSeqFour_eq_binet`, `ratRecipSumSet_four_eq` |
| §3.1 Lemma 3.1, Lemma 3.2, Theorem 3.3 | `NormalizedValues.lean` | `vietaSeqThree_two_mul_eq`, `gcd_vietaSeqThree_two_mul_sub_one`, `gcd_vietaSeqThree_two_mul`, `vietaSeqThree_succ_eq_mul_gcd`, `normalizedSum_and_intQuot_vietaSeqThree` |
| §3.2 Theorem 3.4 & Theorem 3.5 | `NormalizedValues.lean` | `lucasEvenFour`, `lucasOddFour`, `gcd_vietaSeqFour_two_mul`, `gcd_vietaSeqFour_two_mul_sub_one`, `vietaSeqFour_succ_eq_mul_gcd`, `normalizedSum_and_intQuot_vietaSeqFour` |
| §4.1 General `r`, Remark 4.1 (`r = 2`), Conjecture 4.2 | `Generalizations.lean` | `ratRecipSumGenSet`, `two_lt_of_mem_ratRecipSumGenSet`, `diag_mem_ratRecipSumGenSet_iff`, `vietaJumpGenLeft_fst_bounds_of_gt`, `eq_three_or_four_or_six_of_mem_ratRecipSumGenSet_two`, `NormalizedSumTwoConjecture` |
| §4.2 Three-variable equation, Examples 4.3 & 4.4 | `Generalizations.lean` | `ratRecipSumThreeVarIntSet`, `ratRecipSumThreeVarRatSet`, `vietaJumpThreeVar_four_seven_fst`, `vietaJumpThreeVar_four_seven_snd_and_thd_repaired`, `sixty_five_le_add_of_mem_ratRecipSumThreeVarIntSet_two_seven` |
| §4.3 Generalizations & open problems | `Generalizations.lean` | `ratRecipSumCyclicSet`, `ratRecipSumPolyCyclicSet`, `ratRecipSumThreeVarSymSet` |
