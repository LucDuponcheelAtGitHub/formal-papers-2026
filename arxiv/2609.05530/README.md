# Tensor Constructions for Euler Magic Matrices and Proper Examples of Orders 9, 27, 81 and 243

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **arXiv:2609.05530v1** (`math.GM`).

## Source & Attribution

- **Title**: *Tensor constructions for Euler magic matrices and proper examples of orders 9, 27, 81 and 243*
- **Author(s)**: Sanjit Singh Mehat
- **Copyright**: Copyright © 2026 Sanjit Singh Mehat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05530 (`arXiv:2609.05530v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formal result in this directory lives strictly inside `namespace Papers.arxiv_2609_05530` and is exported via [Papers/arxiv-2609.05530.lean](Papers/arxiv_2609_05530/).
- All definitions, intermediate lemmas, propositions, theorems, corollaries, explicit examples, and computational witnesses in `arXiv:2609.05530v1`—including the general-`k` Fourier criterion (`thm:criterion`), the general-prime universal linear-reindexing converse (`thm:converse`), the `p ≤ 3` two-factor bound (`prop:whythree` / `cor:whythree`), the proper tower of orders `9, 27, 81, 243` (`thm:tower` / `tab:tower`), and the exact-arithmetic extensions to orders `729` and `2187` (`prop:computational` / `app:tuples`)—are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Section 9 (`sec:open`) poses open questions (whether proper Euler magic matrices exist in every order `3^k` for `k ≥ 2`, whether `k`-tuples of order-3 orthogonality factors with `9^k` distinct entry-square products exist for every `k`, and whether order `7` or other odd non-power-of-three orders `> 5` admit proper examples), together with the formal reduction showing that an affirmative answer to the `k`-tuple distinct-product question implies existence in every order `3^k` (`exists_proper_eulerMagic_three_pow_of_distinctProducts`).

## Module Map

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| [Basic.lean](Papers/arxiv_2609_05530/Basic.lean) | Def. 1.1 (`def:euler`), Def. 2.1 (`def:factor`), Def. 3.1 (`def:kronlex`) | `IsEulerMagic`, `IsProper`, `IsOrthogonalityFactor`, `entrySquareArray`, `IsSemiMagic`, `baseDigitsEquiv`, `reindexedTensorProd`, `satisfiesSupportCriterion`, `lexKronecker`, `directSumGL` |
| [OrthogonalityFactors.lean](Papers/arxiv_2609_05530/OrthogonalityFactors.lean) | Lem. 2.2 (`lem:semimagic`), Lem. 2.4 (`lem:quaternion`), Lem. 3.2 (`lem:orth`), Lem. 3.12 (`lem:dsum`), Lem. 3.13 (`lem:compose`) | `IsOrthogonalityFactor.isSemiMagic_entrySquareArray`, `quaternionRotation`, `isOrthogonalityFactor_quaternionRotation`, `IsOrthogonalityFactor.reindexedTensorProd`, `reindexedTensorProd_directSumGL`, `satisfiesSupportCriterion_directSumGL_iff`, `IsEulerMagic.lexKronecker` |
| [FourierCriterion.lean](Papers/arxiv_2609_05530/FourierCriterion.lean) | Thm. 3.4 (`thm:criterion`) | `reindexedTensorProd_mainDiag_sum_eq`, `reindexedTensorProd_antiDiag_sum_eq`, `isEulerMagic_reindexedTensorProd` |
| [ConverseAndPrimeBound.lean](Papers/arxiv_2609_05530/ConverseAndPrimeBound.lean) | Thm. 3.5 (`thm:converse`), Prop. 3.7 (`prop:whythree`), Cor. 3.8 (`cor:whythree`), Rem. 3.10 (`rem:mols`) | `satisfiesSupportCriterion_iff_universal`, `exists_gl2_satisfiesSupportCriterion_iff`, `exists_gl2_universal_reindexing_iff`, `gl2_zmod3_satisfiesSupportCriterion_iff`, `reindexL9_coordinate_orth_latin` |
| [PropernessAndNine.lean](Papers/arxiv_2609_05530/PropernessAndNine.lean) | Ex. 2.3 (`ex:factors`), Ex. 3.3 (`ex:necessary`), Cor. 3.11 (`cor:LL`), Thm. 4.1 (`thm:nine`), Thm. 5.2 (`thm:general`), Prop. 6.1 (`prop:properness`), Sec. 9 (`sec:open`) | `factorA9`, `factorB9`, `lexKronecker_factorA9_factorB9_not_eulerMagic`, `reindexL9`, `reindexL27`, `explicitMatrixM9`, `isEulerMagic_explicitMatrixM9`, `isProper_explicitMatrixM9`, `exists_proper_eulerMagic_9`, `exists_eulerMagic_three_pow_prod`, `isProper_reindexedTensorProd_iff`, `exists_proper_eulerMagic_three_pow_of_distinctProducts` |
| [TupleProductCheck.lean](Papers/arxiv_2609_05530/TupleProductCheck.lean) | Kernel verifier and prime-splitting criteria for Prop. 6.1 (`prop:properness`) | `SqTable9`, `Bucket4`, `allTupleProds`, `foldPairMod`, `injective_prod_entrySquareArray_of_bucket4PairMod`, `injective_prod_snoc_of_eight_primes`, `injective_prod_snoc_of_unique_primes`, `injective_prod_cells_of_bucket4PairMod` |
| [Witnesses27_81.lean](Papers/arxiv_2609_05530/Witnesses27_81.lean) | Thm. 5.1 (`thm:tower`) & Table 1 (`tab:tower`), orders 27 and 81 | `witnessMatrix27`, `isEulerMagic_witnessMatrix27`, `isProper_witnessMatrix27`, `exists_proper_eulerMagic_27`, `witnessMatrix81`, `isEulerMagic_witnessMatrix81`, `isProper_witnessMatrix81`, `exists_proper_eulerMagic_81` |
| [Witnesses243_729.lean](Papers/arxiv_2609_05530/Witnesses243_729.lean) | Thm. 5.1 (`thm:tower`) & Table 1 (`tab:tower`), order 243; Prop. 7.1 (`prop:computational`) & App. A (`app:tuples`), order 729 | `witnessMatrix243`, `exists_proper_eulerMagic_243`, `theorem_tower_orders_9_27_81_243`, `witnessMatrix729`, `isEulerMagic_witnessMatrix729`, `isProper_witnessMatrix729`, `exists_proper_eulerMagic_729` |
| [Witnesses2187.lean](Papers/arxiv_2609_05530/Witnesses2187.lean) | Prop. 7.1 (`prop:computational`) & App. A (`app:tuples`), order 2187 | `witnessMatrix2187`, `isEulerMagic_witnessMatrix2187`, `isProper_witnessMatrix2187`, `exists_proper_eulerMagic_2187`, `proposition_computational_729_2187` |
