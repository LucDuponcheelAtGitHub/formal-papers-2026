# A Necessary Condition for Solvability by Radicals (`arXiv:2604.08642`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of Askold Khovanskii's preprint *"A necessary condition for solvability by radicals"* (`arXiv:2604.08642`), following the compiled source `Some_results_of_Galois_theory.tex`.

## Source & Attribution

- **Title**: *A necessary condition for solvability by radicals*
- **Author(s)**: Askold Khovanskii
- **Copyright**: Copyright © 2026 Askold Khovanskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08642 (`arXiv:2604.08642v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and corollaries in `Some_results_of_Galois_theory.tex` are formalized unconditionally under standard Lean axioms, using canonical `Mathlib` types (`IntermediateField`, `AlgEquiv`, `IsSplittingField`, `Polynomial`, `ZMod`, `Subgroup`, `Group.IsSolvable`, and `solvableByRad`), all scoped inside `namespace Papers.arxiv_2604_08642`.

In addition to the paper's proof of the necessary condition for solvability by radicals, `SolvabilityByRadicals.lean` establishes an equivalence with Mathlib's `solvableByRad` intermediate field, and `RationalWitnesses.lean` provides explicit non-degenerate witnesses over `ℚ`, including a strictly increasing two-step radical tower `ℚ ⊂ ℚ(√2) ⊂ ℚ(√2, √(1 + √2))` and the degree-`6` non-abelian `S_3` splitting field of `X ^ 3 - 2`.

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 1–4 | Normal extensions, Galois group order, lifting, fixed fields, quotients, Galois-orbit minimal polynomials, subgroup injectivity | [`GaloisFoundations.lean`](Papers/arxiv_2604_08642/GaloisFoundations.lean) | `IsNormalExt`, `galoisGroup_card_eq_finrank`, `exists_ringEquiv_lift_of_map_eq`, `isNormalExt_intermediateField`, `fixedPoints_galoisGroup_eq_bot`, `fixingSubgroupMulEquiv`, `quotientFixingSubgroupMulEquiv`, `galoisOrbitMinpoly_eq_minpoly`, `fixingSubgroup_injective_of_isNormalExt` |
| Section 5 | Nested sets of normal extensions, associated subgroup chains, quotient steps, solvability from commutative steps | [`NormalChains.lean`](Papers/arxiv_2604_08642/NormalChains.lean) | `NestedNormalExt`, `NestedNormalExt.isNormalExt_step`, `associatedSubgroup`, `associatedSubgroup_normal_step`, `associatedQuotientMulEquiv`, `isSolvable_top_of_isMulCommutative_step` |
| Sections 6–7 | Chains of radical extensions, solvability by radicals, nested sets of normal radical extensions, inductive normalization | [`RadicalNormalization.lean`](Papers/arxiv_2604_08642/RadicalNormalization.lean) | `RadicalChain`, `IsSolvableByRadicalsIn`, `IsSolvableByRadicals`, `NestedNormalRadicalExt`, `IsNormalization`, `exists_normalization_in`, `exists_normalization`, `RadicalChain.topToNormalizationTop` |
| Section 8 | Automorphisms of `ZMod n`, Galois groups of cyclotomic and binomial splitting extensions | [`CyclotomicRadicalGalois.lean`](Papers/arxiv_2604_08642/CyclotomicRadicalGalois.lean) | `addAutZModMulEquivUnits`, `exists_subgroup_mulEquiv_units_of_isSplittingField_X_pow_sub_one`, `exists_subgroup_mulEquiv_zmod_of_isSplittingField_X_pow_sub_C`, `exists_subgroup_mulEquiv_pi_zmod_of_isSplittingField_prod` |
| Section 9 | Necessary condition for solvability by radicals and Mathlib `solvableByRad` bridge | [`SolvabilityByRadicals.lean`](Papers/arxiv_2604_08642/SolvabilityByRadicals.lean) | `NestedNormalRadicalExt.isSolvable_top`, `isSolvable_galoisGroup_of_isSolvableByRadicalsIn`, `isSolvable_galoisGroup_of_isSolvableByRadicals`, `isSolvableByRadicals_iff_rootSet_subset_solvableByRad` |
| Witnesses | Non-degenerate rational radical towers and `S_3` splitting field of `X ^ 3 - 2` | [`RationalWitnesses.lean`](Papers/arxiv_2604_08642/RationalWitnesses.lean) | `witnessNestedRadicalChainRat`, `witnessNestedRadicalChainRat_strictMono`, `witness_exists_normalization_rat`, `isSolvableByRadicals_X_pow_three_sub_two_rat`, `isSolvable_galoisGroup_X_pow_three_sub_two_rat`, `finrank_splittingField_X_pow_three_sub_two_rat`, `not_isMulCommutative_galoisGroup_X_pow_three_sub_two_rat` |
| Umbrella | Public re-export of all modules | [`../arxiv-2604.08642.lean`](Papers/arxiv_2604_08642/) | Re-exports all six modules above |
