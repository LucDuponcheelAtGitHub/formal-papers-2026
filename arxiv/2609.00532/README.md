# Solutions to Three Conjectures and an Open Problem on Binary BCH Codes (`arXiv:2609.00532v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Solutions to Three Conjectures and an Open Problem on Binary BCH Codes*
- **Author(s)**: Xiaoqiang Wang, Jiawei He, Boru Yi, Dabin Zheng
- **Copyright**: Copyright © 2026 Xiaoqiang Wang, Jiawei He, Boru Yi, Dabin Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00532 (`arXiv:2609.00532v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers **100% of the mathematical definitions, lemmas, propositions, theorems, examples, and remarks** in `arXiv:2609.00532v2` (Sections I–IV), verified with zero `sorry`s and proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All paper-specific declarations live inside `namespace Papers.arxiv_2609_00532` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Coding.bchCode`, `Coding.bchDefiningSet`, `Coding.bchGenPoly`, `ZMod.cyclotomicCoset`, `ZMod.IsCosetLeader`, `TauCeti.LinearCode`, `Set.hammingMinDist`).

## Module Map

- `Papers/arxiv_2609_00532.lean`: top-level umbrella module re-exporting all five paper submodules.
- `Papers/arxiv_2609_00532/Preliminaries.lean`: Section II root-tuple membership criteria (`mem_bchCode_three_one_of_aeval_eq_zero`, `mem_bchCode_five_one_of_aeval_eq_zero`, Lemma 2), minimum-distance upper bounds from 3- and 5-root tuples, Galois-field extension invariance (`bchCode_map_algebraMap_eq`, `exists_extension_hom_galoisField_two`), order-`5` and order-`21` five-root lemmas, and primitive narrow-sense binary BCH code parameters (`primitive_bch_three_one_parameters` (Lemma 3), `primitive_bch_five_one_parameters` (Lemma 4)).
- `Papers/arxiv_2609_00532/FamilyOneAndThree.lean`:
  - Section III.A (`n = (2^{2s} + 1)(2^s - 1)`, `s ≥ 2`): `exists_five_roots_family_one` (Lemma 6), `bch_family_one_five_one_parameters` (Theorem 7, settling Conjecture 4.8 of Chen–Xie–Ding: `[n, n - 8s, 5]`), `example_family_one_s_eq_two` (Example 9: `[51, 35, 5]`), and `example_family_one_s_eq_three` (Example 10: `[455, 431, 5]`).
  - Section III.C (`n = (4^s - 1)/3`, `s ≥ 4`): `exists_five_roots_family_three` (Lemma 20), `bch_family_three_five_one_parameters` (Theorem 21, settling Conjecture 6.9 of Chen–Xie–Ding: `[n, n - 4s, 5]`), `remark_family_three_small_s` (Remark 22: `s = 2` gives `[5, 1, 5]` and `s = 3` gives `[21, 12, 5]`), and `example_family_three_s_eq_four` (Example 23: `[85, 69, 5]`).
- `Papers/arxiv_2609_00532/FamilyTwoCubic.lean`: Section III.B Part 1 (`n = 2^{2s} + 2^s + 1`, `s ≥ 2`): `exists_irreducible_cubic_char_two` (Lemma 11), `bch_family_two_three_one_parameters` (Theorem 12, settling Conjecture 5.3 of Chen et al.: `[n, n - 3s, 3]`), `example_family_two_three_one_s_eq_two` (Example 14: `[21, 15, 3]`), and `example_family_two_three_one_s_eq_three` (Example 15: `[73, 64, 3]`).
- `Papers/arxiv_2609_00532/FamilyTwoQuintic.lean`: Section III.B Part 2 (`n = 2^{2s} + 2^s + 1`, `s ≥ 3`): `exists_five_roots_family_two` (Lemma 16), `bch_family_two_five_one_parameters` (Theorem 17: `[n, n - 6s, 5]`), `example_family_two_five_one_s_eq_four` (Example 18: `[273, 249, 5]`), and `remark_family_two_five_one_counterexamples` (Remark 19: `d(\mathcal{C}_{(2, 73, 5, 1)}) = 6` for `s = 3` and `d(\mathcal{C}_{(2, 7, 5, 1)}) = 7` for `s = 1`).
- `Papers/arxiv_2609_00532/OpenProblem.lean`: Section IV: `dim_bchCode_zero_ge_half_sub_one` (Proposition 24), `open_problem_family_one_and_two` (Theorem 25, settling Open Problem 8.4 of Chen, Li, Shi, and Yuan for `n = (2^{2s}+1)(2^s-1)` and `n = 2^{2s}+2^s+1`), `example_open_problem_counterexample_nineteen` (Example 26: `n = 19`, `s = 18`, `λ = 13797`, where no `(δ, b)` achieves `dim ≥ 9` and `d ≥ √19 / 2`), and `open_problem_family_three_sufficient` (Theorem 27, sufficient condition `4n ≥ s^2` for `n = (2^s - 1)/λ ≥ 5`, `λ > 1`).

## Shared `PaperLib` Modules

- `PaperLib/InformationTheory/Coding/BCHCode/Basic.lean`: `ZMod.IsCosetLeader`, `ZMod.cosetLeader`, `Coding.bchDefiningSet`, `Coding.bchCosetLeaders`, `Coding.definingSet`, `Coding.bchGenPoly`, `Coding.bchCode`, `Coding.finrank_bchCode`, and basic cyclotomic coset-leader cardinality bounds (Lemma 1).
- `PaperLib/InformationTheory/Coding/BCHCode/Bounds.lean`: Vandermonde BCH lower bound (`Coding.bch_bound_of_forall_aeval_eq_zero`, `Coding.bch_le_hammingMinDist_bchCode`, Lemma 5), primitive-root invariance (`Coding.isPermutationEquivalent_bchCode`), zero-sum weight upper bound (`Coding.hammingMinDist_bchCode_le_of_finset_roots`), and concrete binary BCH witnesses.
