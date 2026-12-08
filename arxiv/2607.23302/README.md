# Optimality of Wouter van Doorn's Upper Bound for the Mayer–Erdős Farey Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Optimality of Wouter van Doorn's Upper Bound for the Mayer–Erdős Farey Problem*
- **Author(s)**: Ricky Cipollini
- **Copyright**: Copyright © 2026 Ricky Cipollini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23302 (`arXiv:2607.23302v1`, July 25, 2026); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, unconditional Lean 4 formalization (proved under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`s or external axioms) of Ricky Cipollini's preprint *Optimality of Wouter van Doorn's Upper Bound for the Mayer--Erdős Farey Problem* (`arXiv:2607.23302`, compiled from `Erdos1005.tex`).

Two reduced fractions $a / b < c / d$ in the Farey sequence $\mathcal{F}_n$ are *badly ordered* if $a < c$ and $b > d$, and *similarly ordered* otherwise. Letting $f(n)$ (`minBadlyOrderedCount n`) be the minimum number of Farey fractions strictly between two badly ordered fractions in $\mathcal{F}_n$ (and $K(n) = f(n) + 1$ for $n \ge 4$, `maxSimilarlyOrderedRange n`, in the indexing convention of Erdős Problem 1005), the formalization proves

$$f(n) = \left(\frac{1}{4} + o(1)\right)n, \qquad \lim_{n \to \infty} \frac{f(n)}{n} = \lim_{n \to \infty} \frac{K(n)}{n} = \frac{1}{4}.$$

All paper-specific definitions, lemmas, theorems, and instances reside inside `namespace Papers.arxiv_2607_23302`.

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1–2 | `Defs.lean` | `IsBadlyOrdered`, `IsSimilarlyOrdered`, `interveningFareyCount`, `minBadlyOrderedCount`, `maxSimilarlyOrderedRange`, `maxSimilarlyOrderedRange_eq_succ`, `elemInterval`, `elemIntervalCount`, `IsAdmissibleElemParams`, `isAdmissibleElemParams_of_isBadlyOrdered`, `le_minBadlyOrderedCount_of_forall_elemIntervalCount` |
| Section 3 | `Auxiliary.lean` | `primitiveProgFinset`, `mem_primitiveProgFinset`, `mem_primitiveProgFinset_neg`, `exists_modEq_primitive_progression`, `exists_modEq_primitive_progression_neg`, `abs_card_primitiveProgFinset_sub_le`, `abs_card_primitiveProgFinset_neg_sub_le`, `abs_card_fareyFinset_Ioo_sub_le`, `abs_card_fareyFinset_interval_sub_le`, `farey_gap_identities`, `exists_isConsecutiveFarey_enclosing`, `sum_card_divisors_Ico_le` |
| Section 3 | `TotientIncrements.lean` | `totientS`, `totientPhi`, `totientRecipSum`, `totientF`, `sum_primes_inv_sq_lt`, `four_mul_totientPhi_ge_mul_succ`, `four_mul_totientPhi_ge_succ_sq`, `totientS_add_sub_ge_of_one_le`, `totientS_add_sub_ge_of_two_le`, `totientS_nat_ge`, `totientS_ge_of_two_le` |
| Section 4 opening & Section 4.1 | `SmallRationalCase.lean` | `elemInterval_length_gt_inv`, `elemIntervalCount_ge_of_b_le`, `sum_card_primitiveProgFinset_le_filter_left`, `sum_card_primitiveProgFinset_neg_le_filter_right`, `elemIntervalCount_ge_of_small_rational`, `weightedTruncatedSum`, `weightedShiftedTruncatedSum`, `weightedTruncatedSum_eq_mul_sub`, `weightedTruncatedSum_ge`, `weightedTruncatedSum_sub_shifted_le` |
| Section 4.2 | `LowerBound.lean` | `elemIntervalCount_ge_of_no_small_rational_right`, `elemIntervalCount_ge_of_no_small_rational_left`, `elemIntervalCount_ge_of_b_gt`, `elemIntervalCount_uniform_lower_bound`, `minBadlyOrderedCount_lower_bound` |
| Section 5 (`The upper bound`) | `UpperBound.lean` | `vanDoornLeft`, `vanDoornRight`, `vanDoornLeft_mem_fareyFinset`, `vanDoornRight_mem_fareyFinset`, `vanDoorn_isBadlyOrdered`, `interveningFareyCount_vanDoorn_le`, `div_four_le_interveningFareyCount_vanDoorn`, `abs_interveningFareyCount_vanDoorn_sub_le`, `minBadlyOrderedCount_le_div_add`, `minBadlyOrderedCount_upper_bound` |
| Section 1 & Section 6 | `MainResults.lean` | `minBadlyOrderedCount_asymptotic_eps`, `isLittleO_minBadlyOrderedCount_sub`, `tendsto_minBadlyOrderedCount_div`, `maxSimilarlyOrderedRange_asymptotic_eps`, `isLittleO_maxSimilarlyOrderedRange_sub`, `tendsto_maxSimilarlyOrderedRange_div`, `mayer_erdos_farey_main` |
| Umbrella re-export | `../arxiv-2607.23302.lean` | Re-exports all seven modules |

## Verification

Built and checked against `Papers.arxiv_2607_23302` (`lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, `lake exe axioms --module`, and static hygiene checks) with zero `sorry`s, zero warnings, and standard axioms only.

## Related formalizations

- **Companion Lean formalization (Ricky Cipollini)** ([https://github.com/Woett/Lean-files](https://github.com/Woett/Lean-files)) — Original Lean formalization referenced in arXiv:2607.23302; this Lean 4 package is an independent AI-generated formalization from the paper.
