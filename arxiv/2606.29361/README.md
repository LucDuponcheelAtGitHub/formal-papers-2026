# Formalization of `arXiv:2606.29361`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ricky Cipollini's preprint *"A sharp 5/8 bound for an Erdős–Sós
pairwise-sums problem"*, resolving Erdős Problem 865 by proving `f₃(N) = (5 / 8) N + O(1)`.

## Formalization Notes

- **Source checked**: `Erdos865.tex` (`arXiv:2606.29361`, submitted 2026-06-28, lines 1–453).
- **Status**: None.

No mathematical discrepancies were found in the compiled LaTeX source of `arXiv:2606.29361`. All
definitions, intermediate lemmas (`lem:folded`, `lem:folding`), strong-induction case analyses in
Section 4, main theorem (`thm:main`), and Section 5 lower-bound construction formalize faithfully
under standard Lean axioms.

## Source & Attribution

- **Title**: *A sharp 5/8 bound for an Erdős–Sós pairwise-sums problem*
- **Author(s)**: Ricky Cipollini
- **Copyright**: Copyright © 2026 Ricky Cipollini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29361 (`arXiv:2606.29361v1`); arXiv math.CO (2026), submitted 2026-06-28 (`Erdos865.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2606_29361`.
- **Unproved Remark**: Stijn Cambie's conjectural exact formula `⌊5N / 8 + 2⌋ - 1_{N ≡ 5 (mod 8)}` for the maximum triple-free size outside `{1, 2, 13, 14, 21}` (Section 5, lines 431–435) is an open conjecture mentioned in passing in the paper and is not asserted.

## Module Structure

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_29361/Defs.lean` | Sections 1–3 definitions & reflection symmetry | `HasPairwiseSumTriple`, `IsTripleFree`, `pairwiseSumThreshold`, `IsFoldedSumFree`, `foldedLowSums`, `foldedHighSums`, `foldedCollisions`, `foldedReflect`, `card_foldedCollisions_foldedReflect`, `pivotLeft`, `pivotRight`, `pivotBoth`, `pivotExterior`, `card_pivotLeft_add_card_pivotRight` |
| `Papers/arxiv_2606_29361/FoldedAdditive.lean` | Section 2 (`lem:folded`) | `card_four_union_bound`, `four_mul_card_le_add_four_mul_foldedCollisions`, `card_sub_card_foldedCollisions_le` |
| `Papers/arxiv_2606_29361/Folding.lean` | Section 3 (`lem:folding`, `\eqref{eq:collisions-empty}`) | `isFoldedSumFree_pivotBoth`, `foldedCollisions_pivotBoth_subset_pivotExterior`, `four_mul_card_pivotLeft_add_card_pivotRight_le`, `card_pivotLeft_add_card_pivotRight_le`, `card_pivotLeft_add_card_pivotRight_le_simple` |
| `Papers/arxiv_2606_29361/Sharpness.lean` | Section 5 & lower bound on `f₃(N)` | `sharpnessExample`, `card_sharpnessExample`, `isTripleFree_sharpnessExample`, `pairwiseSumThreshold_eight_mul_ge`, `pairwiseSumThreshold_ge_five_eighths_sub`, `not_exists_lt_five_eighths_bound` |
| `Papers/arxiv_2606_29361/UpperBound.lean` | Section 4, Section 1 (`thm:main`), Abstract asymptotic | `four_mul_card_le_of_isTripleFree_two_mul`, `card_le_of_isTripleFree_two_mul`, `eight_mul_card_le_of_isTripleFree`, `card_le_of_isTripleFree`, `hasPairwiseSumTriple_of_card_ge`, `exists_const_hasPairwiseSumTriple`, `pairwiseSumThreshold_le`, `pairwiseSumThreshold_asymptotic` |
| `Papers/arxiv_2606_29361.lean` | Umbrella re-export | Publicly re-exports all five modules |

## Main Results

- **Folded additive lemma (`lem:folded`)**: For `B ⊆ [1, m - 1]` satisfying `IsFoldedSumFree m B`, `|B| - |C(B)| ≤ m / 4 + 2` (`card_sub_card_foldedCollisions_le`).
- **Folding lemma (`lem:folding`)**: Around any pivot `h ∈ A` of a triple-free set `A`, `|X| + |Y| ≤ (5 / 4) h - |E \ C(B_h)| + 1` (`card_pivotLeft_add_card_pivotRight_le`).
- **Even-interval induction bound (`\eqref{eq:even-target}`)**: Every triple-free `A ⊆ [1, 2H]` satisfies `|A| ≤ (5 / 4) H + 6` (`card_le_of_isTripleFree_two_mul`).
- **Main theorem (`thm:main`)**: There exists `C > 0` (`C = 7` explicitly in `hasPairwiseSumTriple_of_card_ge`) such that every `A ⊆ [1, N]` with `|A| ≥ (5 / 8) N + C` contains a pairwise-sum triple (`exists_const_hasPairwiseSumTriple`).
- **Sharpness & Asymptotic**: `[M, 2M] ∪ [4M, 8M]` is triple-free of size `5M + 2`, showing `f₃(8M) ≥ 5M + 3`, `f₃(N) ≥ (5 / 8) N - 4`, `5 / 8` is best possible (`not_exists_lt_five_eighths_bound`), and `|f₃(N) - (5 / 8) N| ≤ 61 / 8` for all `N : ℕ` (`pairwiseSumThreshold_asymptotic`).

## Related formalizations

- **Companion Lean formalization (Ricky Cipollini)** ([https://github.com/mrricky22/erdos-865-lean](https://github.com/mrricky22/erdos-865-lean)) — Original Lean formalization referenced in arXiv:2606.29361; this Lean 4 package is an independent AI-generated formalization from the paper.
