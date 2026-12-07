# Affine Copies of Three-Point Patterns in Sets of Integers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samuel Korsky, *Affine Copies of Three-Point Patterns in Sets of Integers* (`arXiv:2609.02308v1`).

## Source & Attribution

- **Title**: *Affine Copies of Three-Point Patterns in Sets of Integers*
- **Author**: Samuel Korsky
- **Source**: [arXiv:2609.02308](https://arxiv.org/abs/2609.02308) (`arXiv:2609.02308v1`, `math.NT`, publication date `2026-09-02`; staged LaTeX source dated August 29, 2026)
- **Copyright**: Copyright © 2026 Samuel Korsky (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Distributed as-is, without warranties of any kind (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_02308.lean`, `Papers/arxiv_2609_02308/*.lean`), and `README.md` are an AI-generated formalization adapted and modified from the original LaTeX source preprint.
- **Non-Endorsement**: The original author (Samuel Korsky) is not affiliated with and does not endorse this formalization.

## Scope

All theorems, propositions, and lemmas proved in the paper are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

- **Three-set linear equation bound** (Lev–Pinchasi): proved under standard Lean axioms via an L-shaped chain decomposition in `PaperLib.Combinatorics.Additive.ThreeSetLinear` (`Finset.card_add_add_eq_zero_le`, `Finset.card_threeSetLinear_le`).
- **Weighted clique-free and residue-cycle bounds** (Motzkin–Straus and fixed-difference cycle telescoping): proved under standard Lean axioms via `PaperLib.Combinatorics.TopologicalIndex.Degree` (`SimpleGraph.edgeWeightSum`), `PaperLib.Combinatorics.SpectralGraph.SpectralTuran` (`SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_le`, `SimpleGraph.dotProduct_adjMatrix_mulVec_eq_two_mul_edgeWeightSum`), and `PaperLib.Combinatorics.Additive.ResidueMatching` (`ZMod.residueMatchingSum_le_min`, `ZMod.residuePairSum_le`, `ZMod.residueOrderedPairSum_le_one_third_of_odd`).
- **External background remarks**: Two lower bounds cited solely in the introduction prose from external papers—Aaronson's general `1/12` and `1/24` bounds and Ábrego–Fernández-Merchant–Katz–Kolesnikov's `3/16` positive-dilation construction for `{0, 1, 3}`—are not proved in the paper and are not formalized here. All interval lower bounds proved in the paper (`1/(2b) ≤ γ_P^+`, `1/b ≤ γ_P`, `1/3 ≤ γ_{\{0,1,3\}}`), the exact constants for `{0, 1, 2}` (`γ_{\{0,1,2\}}^+ = 1/4`, `γ_{\{0,1,2\}} = 1/2`), and all main upper bounds (`99/400`, `13/28`, `47/122`) are formalized.

## Formalization Notes

All 16 theorem-like statements in `arXiv:2609.02308v1` (Proposition 1.1, Theorems 1.2–1.4, and all supporting lemmas and propositions across Sections 2–5) are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no divergences from the paper:

- **Mild hypothesis generalizations**:
  - `Papers.arxiv_2609_02308.posCopyCount_le_sub_spreadLoss` (Lemma 2.1) omits the unused coprimality assumption `Nat.Coprime a q`.
  - `Papers.arxiv_2609_02308.spreadLoss_H_nonneg` (Lemma 3.2) is proved for every integer `2 ≤ p`, generalizing primality of `p`.
  - `Papers.arxiv_2609_02308.numeric_thirteen_twentyEight_le` (Lemma 4.3) assumes only `u ≤ 1 / 3` without requiring `0 ≤ u`.
- **Zero-coordinate limiting convention**: In `Papers.arxiv_2609_02308.splitCorrectionV_add_sum_sq_mul_K_le` (Lemma 5.3), the prefactor `0 ^ 2 * twoTargetK (p j / 0) (p k / 0) = 0` matches the paper's limiting convention at zero coordinates.

## Module Structure & Source Correspondence

| Source Item / Section | Lean Module | Key Declarations (`Papers.arxiv_2609_02308.*` / `PaperLib`) |
|:--- |:--- |:--- |
| Section 1 (`eq:def-MP-plus`, `eq:def-MP`, `eq:reflection-relations`, `eq:general-pattern-equation`, `eq:main-equation-intro`) | `Papers/arxiv_2609_02308/Basic.lean` | `posCopyCount`, `copyCount`, `maxPosCopyCount`, `maxCopyCount`, `posCopyDensity`, `copyDensity`, `posCopyCount_neg`, `copyCount_eq_add_reflect`, `copyCount_eq_card_linearSol`, `copyCount_one_three_eq_card` |
| Proposition 1.1 (`prop:benchmarks`), `{0, 1, 2}` exact densities | `Papers/arxiv_2609_02308/Basic.lean` | `posCopyCount_le_floor_sq_div_four`, `copyCount_le_two_mul_floor_sq_div_four`, `posCopyCount_Icc_one`, `copyCount_Icc_one`, `abs_posCopyCount_Icc_one_sub_le`, `posCopyCount_Icc_one_sub_isBigO`, `abs_copyCount_Icc_one_sub_le`, `copyCount_Icc_one_sub_isBigO`, `posCopyDensity_one_two`, `copyDensity_one_two`, `one_third_le_copyDensity_one_three` |
| Section 2.1, Lemma 2.1 (`lem:residue-spread`) | `Papers/arxiv_2609_02308/ResidueSpread.lean` | `residueClass`, `residueQuot`, `residueExcess`, `spreadLoss`, `posCopyCount_le_sub_spreadLoss_even`, `posCopyCount_le_sub_spreadLoss` |
| Section 2.2, Lemma 2.2 (`lem:fixed-difference`) | `PaperLib/Combinatorics/Additive/ResidueMatching.lean`, `PaperLib/Combinatorics/SpectralGraph/SpectralTuran.lean`, `PaperLib/Combinatorics/TopologicalIndex/Degree.lean` | `SimpleGraph.edgeWeightSum`, `SimpleGraph.CliqueFree.dotProduct_adjMatrix_mulVec_le`, `ZMod.residueMatchingSum_le_min`, `ZMod.residuePairSum_le` |
| Section 2.3, Lemma 2.3 (`lem:three-set`) | `PaperLib/Combinatorics/Additive/ThreeSetLinear.lean` | `Real.threeSetPhi`, `Real.threeSetPhi_eq_posPart`, `Real.oneSubPosSq`, `Real.threeSetPhi_le_mul_oneSubPosSq`, `Finset.card_add_add_eq_zero_le`, `Finset.card_threeSetLinear_le` |
| Section 3 (`prop:largest-class-split`, `lem:numeric-99`) & Theorem 1.2 (`thm:positive-general`) | `Papers/arxiv_2609_02308/PositiveDilation.lean` | `posCopyCount_le_largestClass_split`, `spreadH`, `spreadLoss_H_nonneg`, `posCopyCount_le_ninetyNine_fourHundredths`, `posCopyDensity_le_ninetyNine_fourHundredths`, `one_div_two_mul_le_posCopyDensity_le` |
| Section 4 (`lem:odd-prime`, `lem:adjacent-pair-bound`, `lem:numeric-13-28`, `prop:opposite-differences`) & Theorem 1.3 (`thm:both-signs-general`) | `Papers/arxiv_2609_02308/BothSigns.lean` | `exists_odd_prime_dvd_diff_of_ne_one_two`, `ZMod.residueOrderedPairSum_le_one_third_of_odd`, `numeric_thirteen_twentyEight_le`, `residueThreeSetJ_add_neg_le`, `copyCount_le_thirteen_twentyEighths_of_odd_prime`, `minOddPrimePowPenalty`, `copyCount_le_thirteen_twentyEighths_min`, `copyDensity_le_thirteen_twentyEighths` |
| Section 5 (`lem:uneven-three-split`, `lem:two-target-sizes`, `lem:one-three-way-split`) & Theorem 1.4 (`thm:47-122`) | `Papers/arxiv_2609_02308/Pattern013.lean` | `equalSplitF_sub_threeClassJ_ge`, `threeClassJ_add_sub_V_le_twoTargetK`, `splitCorrectionV_add_sum_sq_mul_K_le`, `one_three_way_split_equality_witness`, `copyCount_one_three_le`, `copyDensity_one_three_le`, `one_third_le_copyDensity_one_three_le` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2609_02308
```
