# Formalization of *A Lean-Certified Proof of $K_8(4, 2) = 23$* (`arXiv:2606.16688v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Andreas Florath's
preprint *A Lean-Certified Proof of $K_8(4, 2) = 23$* (`arXiv:2606.16688v1`), proving the exact
octonary covering number identity

$$\mathrm{TauCeti.minCoveringCard}\;8\;4\;2 = 23$$

under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Lean-Certified Proof of $K_8(4, 2) = 23$*
- **Author(s)**: Andreas Florath
- **Copyright**: Copyright © 2026 Andreas Florath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16688 (`arXiv:2606.16688v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Upper bound ($K_8(4, 2) \le 23$)**: Formalizes the explicit 23-word code in
  `Fin 4 → Fin 8`, verifies that its cardinality is `23`, verifies exhaustive radius-2 covering
  over all $8^4 = 4096$ ambient words via a decidable Boolean checker bridged to `hammingDist`,
  and deduces `TauCeti.coveringRadius ≤ 2` and `TauCeti.minCoveringCard 8 4 2 ≤ 23`.
- **Auxiliary $7$-ary lower bound ($K_7(3, 1) \ge 22$)**: Formalizes coordinate deletion,
  length-3 symbol fibers, missing tail symbol sets, the forced tail-pair inclusion lemma, and the
  counting proof of `22 ≤ TauCeti.minCoveringCard 7 3 1`.
- **Structural reductions and $\le 21$-word exclusion ($K_8(4, 2) \ge 22$)**: Proves the baseline
  fiber bound `2 ≤ (fiber C i a).card` for covers of size at most `22`, defines fiber excess and
  missing-pair graphs `E_{ij}`, establishes the row/column missing-degree bounds and the
  four-partite missing-pair clique obstruction, excludes all covers with at most `21` words, and
  deduces that any `22`-word cover has balanced `(0, 1)` fiber excess (six symbols of excess `1`
  and two symbols of excess `0` in every coordinate).
- **22-word profile classifier (Certificates A and B)**: In Section 5.4 of the paper, the two
  finite classification claims over canonical balanced lower profiles are discharged via external
  CNF formulas and LRAT refutations (`data/K_8_4_2/lrat/`, which are external to the arXiv TeX
  bundle). Here, both classification theorems—forcing `E_{01}` into `3+3+2` cross-block form and
  promoting to a common `3+3+2` block system across all six coordinate pairs—are proved directly in
  standard Lean axioms by an elementary combinatorial counting argument, and then bridged via
  coordinatewise `Equiv.Perm (Fin 8)` relabelings to arbitrary `22`-word covers.
- **Common block contradiction and exact value ($K_8(4, 2) = 23$)**: Formalizes the length-4
  binary strength-two array obstruction (`5 ≤ D.card`, with an explicit `5`-row sharpness witness),
  partitions any hypothetical `22`-word cover with a common `3+3+2` block system into three
  components whose `2`-symbol component yields an impossible `≤ 4`-row binary strength-two array,
  and concludes `23 ≤ TauCeti.minCoveringCard 8 4 2` and `TauCeti.minCoveringCard 8 4 2 = 23`.

## Section-to-Module Map

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| §4 (`prop:k842-upper`) | `UpperBound.lean` | `octonaryFourRadiusTwoCode`, `octonaryFourRadiusTwoCode_card`, `octonaryFourRadiusTwoCode_covers`, `minCoveringCard_eight_four_two_le` |
| §5.1 (`lem:k731-forced-pair`, `lem:k731-lower`) | `SevenAryLower.lean` | `coordDeleteThree`, `forced_tail_pair_subset_of_fiber_cover_seven`, `twenty_two_le_card_of_cover_seven_three_one`, `twenty_two_le_minCoveringCard_seven_three_one` |
| §§5.1–5.4 (`lem:fiber-lower`, `def:fiber-excess`, `def:missing-profile`, `eq:missing-neighbor-row-bound`, `lem:missing-clique`, `prop:no-five-excess`) | `FibersAndGraphs.lean` | `two_le_card_fiber_of_cover_le_twenty_two`, `fiberExcess`, `missingPairGraph`, `no_missingPair_four_clique_of_cover`, `not_card_le_twenty_one_of_cover`, `twenty_two_le_minCoveringCard_eight_four_two`, `card_filter_fiberExcess_eq_one_of_cover_card_eq_twenty_two` |
| §5.4 (`subsec:profile-classifier`, Certificates A & B) | `CanonicalProfile.lean` | `IsCanonicalBalancedLowerProfile`, `HasCommonThreeThreeTwoBlocks`, `canonicalCrossBlockProfile_isCanonicalBalancedLowerProfile`, `canonicalBalancedLowerProfile_e01_crossBlock`, `canonicalBalancedLowerProfile_exists_common_blocks`, `canonicalBalancedLowerProfile_e01_fixed_aligned` |
| §5.4 (`prop:profile-classifier`) | `ProfileClassifier.lean` | `relabelProfile`, `exists_relabel_isCanonicalBalancedLowerProfile_of_cover_card_eq_twenty_two`, `exists_relabel_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two`, `exists_commonThreeThreeTwoBlocks_of_cover_card_eq_twenty_two` |
| §5.5 (`subsec:common-block-contradiction` binary lemma) | `BinaryStrengthTwo.lean` | `IsStrengthTwoBinaryArray`, `four_le_card_of_isStrengthTwoBinaryArray`, `no_binary_four_column_strength_two_at_most_four_rows`, `exists_strengthTwoBinaryArray_five_rows` |
| §5.5 (`prop:block-contradiction`, `thm:k842-lower`) & §1 ($K_8(4, 2) = 23$) | `BlockContradiction.lean` | `blockComponent`, `not_card_le_twenty_two_of_hasCommonThreeThreeTwoBlocks`, `twenty_three_le_card_of_cover_eight_four_two`, `twenty_three_le_minCoveringCard_eight_four_two`, `minCoveringCard_eight_four_two` |
| Full paper export | `../arxiv-2606.16688.lean` | Re-exports all modules above |

## Related formalizations

- **Companion Lean formalization (Andreas Florath)** ([https://github.com/florath/covering-codes-lean](https://github.com/florath/covering-codes-lean)) — Original Lean formalization referenced in arXiv:2606.16688; this Lean 4 package is an independent AI-generated formalization from the paper.
