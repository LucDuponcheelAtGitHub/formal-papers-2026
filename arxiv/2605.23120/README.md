# Formalization of *The Closure of LCD-to-GI Reductions via Generalized Inner Products* (`arXiv:2605.23120v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Closure of LCD-to-GI Reductions via Generalized Inner Products*
- **Author(s)**: Keita Ishizuka
- **Copyright**: Copyright © 2026 Keita Ishizuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23120 (`arXiv:2605.23120v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2605_23120` with zero `sorry`s. All results build under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `giReduction_quasipoly_time_via_babai` additionally relying on the allowlisted external megatheorem `PaperLib.Computability.babai_graphIso_quasiPolyTime` (Babai's 2016 quasipolynomial-time Graph Isomorphism bound, also recorded in `formalization.yaml`).

Every mathematical definition, lemma, proposition, theorem, corollary, algorithm correctness property, complexity reduction, worked example, asymptotic coverage limit, Table 1 bound, and Appendix mass formula in `arXiv:2605.23120v2` (`main.tex`) is proved in full, built on shared coding-theory, linear-algebra, bilinear-form, and complexity infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Verified algebraic, algorithmic, and combinatorial core**: Generalized Massey theorem, permutation-invariant structure matrices `aI + bJ`, complete characterization of valid projector reductions in all finite characteristics, complete characterization of GI-reducible codes and characteristic-`2` collapse, rank-perturbation dimension bound, Witt decomposition/extension, Weil's quadratic-form zero count, Algorithm 1 soundness/completeness, `O(n^3)` Stage 1 field-operation complexity with an `O(n^2 log q)` unweighted simple-graph gadget reduction and Babai quasipolynomial-time bound, exact enumeration of `K(n, q)` and `L(n, k, q)` in both odd and even characteristics, Weyl orthogonal group orders, `L^ε(n, k, q)` type-`ε` mass formulas, Section 6 enumeration, Section 7 coverage fractions and asymptotic/fixed-dimension limits, and all 14 rows across `q ∈ {3, 5, 7}` in Table 1.
- **SageMath listing (Appendix C)**: The SageMath brute-force validation script printed in Appendix C is illustrative source code rather than a mathematical theorem; both the general algorithmic correctness theorem and the Table 1 counts that Appendix C validates empirically are formally verified in [`Characterization.lean`](Papers/arxiv_2605_23120/Characterization.lean) and [`Coverage.lean`](Papers/arxiv_2605_23120/Coverage.lean).

## Formalization Notes

None.

## Module Map

Module directory: [`Papers/arxiv_2605_23120/`](Papers/arxiv_2605_23120/).

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2605_23120/Basic.lean) | §§2.1 (Theorems 2.3–2.4, Example 2.5), 2.3 (Definition 2.12, Remark 2.14), §3 (Definition 3.1, Theorem 3.2), §4 (Definition 4.1) | `IsGraphIso`, `permCode`, `mDual`, `mHull`, `IsMLCD`, `finrank_mHull_eq_sub_rank`, `IsOrthProjector`, `genProj`, `codeProj`, `isMLCD_iff_isUnit_gram`, `isOrthProjector_genProj`, `isOrthProjector_codeProj`, `bardet_gi_reduction`, `affineAllOnes`, `det_affineAllOnes`, `IsMLCD.permCode`, `IsGIReducible`, `example_lcd_reduction` |
| [`BilinearStructure.lean`](Papers/arxiv_2605_23120/BilinearStructure.lean) | §2.2 (Remark 2.7, Lemmas 2.8–2.9), discriminant & `mLCDCount` | `IsCongruent`, `exists_hyperbolic_partner`, `exists_congruent_diagonal`, `exists_orthogonal_basis_of_nondegenerate`, `typeDiagMatrix`, `isCongruent_iff_quadraticChar_det_eq`, `isCongruent_iff_bilinForm_equivalent`, `bilinForm_equivalent_iff_quadraticChar_det_eq`, `finrank_mDual`, `mDual_mDual`, `mLCDCount`, `lcdCount`, `mLCDCount_eq_of_isCongruent` |
| [`QuadraticForms.lean`](Papers/arxiv_2605_23120/QuadraticForms.lean) | §2.2 (Theorems 2.10–2.11) & Appendix B.3 (Theorem B.2) | `hyperbolicPlaneMatrix`, `witt_extension_matrix`, `wittBlockEquiv`, `exists_witt_decomposition`, `witt_decomposition_unique`, `card_quadForm_eq_zero`, `natCard_quadForm_eq_zero` |
| [`ValidReductions.lean`](Papers/arxiv_2605_23120/ValidReductions.lean) | §§2.1, 2.3 (Example 2.6, Theorem 2.13), §3 (Definition 3.3, Lemmas 3.4–3.6, Theorem 3.7, Corollary 3.8), §4 (Example 4.5) | `conj_permMatrix_eq_iff_exists_affineAllOnes`, `tfae_sac`, `exists_smul_eq_of_quadForm_eq_zero_iff`, `IsValidProjectorReduction`, `isValidProjectorReduction_iff_perm_invariant`, `isValidProjectorReduction_iff_odd`, `isValidProjectorReduction_iff`, `example_gi_reduction` |
| [`Characterization.lean`](Papers/arxiv_2605_23120/Characterization.lean) | §2.3 (Theorem 2.15), §4 (Lemma 4.2, Theorem 4.3, Corollary 4.4), §5 (Lemmas 5.1–5.2, Algorithm 1, Theorem 5.3) | `mHull_one_eq_euclideanHull`, `abs_finrank_mHull_sub_finrank_hull_le_one`, `exists_hull_orthogonal_complement`, `det_fromBlocks_schur`, `isGIReducible_iff`, `isGIReducible_iff_isLCD_of_ringChar_eq_two`, `euclideanHull_permCode`, `isMLCD_affineAllOnes_of_hull_eq_span_singleton`, `giReductionAlg`, `giReductionAlg_eq_equiv_iff`, `giReductionAlg_decides_of_isGIReducible`, `giReductionAlg_equiv_witness_zmod3`, `giReductionAlg_notGIReducible_witness_zmod3` |
| [`Complexity.lean`](Papers/arxiv_2605_23120/Complexity.lean) | §5 (Proposition 5.4) | `OpResult`, `gaussJordanOp`, `GIStage1Result`, `giReductionStage1`, `giReductionStage1_ops_le`, `giReductionStage1_eq_giReductionAlg`, `GadgetVertex`, `weightedMatrixToSimpleGraph`, `isGraphIso_iff_gadget_iso`, `toFinSimpleGraph`, `toFinSimpleGraph_mem_graphIsoLanguage_iff`, `giReduction_quasipoly_time_via_babai`, `giReduction_stage1_witness_zmod3` |
| [`IsotropicHullCount.lean`](Papers/arxiv_2605_23120/IsotropicHullCount.lean) | §6 (Lemmas 6.1–6.2) | `isotropicNonzeroSumCount`, `isotropicNonzeroSumCount_eq`, `IsValidHullLine`, `validHullLineCount_mul_sub_one_eq`, `hullLineCodeCount`, `hullLineCodeCount_eq_mLCDCount` |
| [`SymplecticCounting.lean`](Papers/arxiv_2605_23120/SymplecticCounting.lean) | Appendix A.3 (symplectic splitting & alternating subspace counting) | `symplecticOverEquiv`, `symplecticCount`, `symplecticCount_two`, `symplecticCount_two_mul` |
| [`CharTwoMass.lean`](Papers/arxiv_2605_23120/CharTwoMass.lean) | Appendix A.3 (characteristic-`2` LCD mass formula) | `lcdCount_zero`, `lcdCount_self`, `lcdCount_even_eq`, `lcdCount_zmod2_four_two` |
| [`TypeOrthogonalGroup.lean`](Papers/arxiv_2605_23120/TypeOrthogonalGroup.lean) | Appendix B (Lemmas B.1, B.3) | `typeSignScalar`, `typeMatrix`, `typeLCDCount`, `refCodePos`, `refCodeNeg`, `isMLCD_and_gram_refCodePos`, `isMLCD_and_gram_refCodeNeg`, `TypeOrthGroup`, `innerDiscSign`, `exists_typeOrthGroup_map_eq` |
| [`TypeOrthGroupOrder.lean`](Papers/arxiv_2605_23120/TypeOrthGroupOrder.lean) | Appendix B.4 (Weyl orthogonal group order formulas) | `natCard_typeOrthGroup`, `natCard_typeOrthGroup_two_mul`, `natCard_typeOrthGroup_two_mul_add_one` |
| [`TypeEpsilonMass.lean`](Papers/arxiv_2605_23120/TypeEpsilonMass.lean) | Appendix A.2 & Appendix B (Equations (4)–(5), Theorem B.4) | `typeLCDStratumCount`, `typeLCDCount_eq_add_strata`, `typeLCDStratumCount_pos_mul`, `typeLCDStratumCount_neg_mul`, `lcdCount_odd_eq`, `typeLCDCount_eq`, `typeLCDCount_eq_of_le` |
| [`Enumeration.lean`](Papers/arxiv_2605_23120/Enumeration.lean) | §4 (Corollary 4.4) & §6 (Lemma 6.2, Theorem 6.3, mod-`4` remark) | `giReducibleCount`, `giReducibleCount_even_eq`, `hullLineCodeCount_eq_typeLCDCount`, `giReducibleCount_eq`, `giReducibleCount_odd_eq`, `giReducibleCount_eq_of_card_mod_four_eq_one`, `giReducibleCount_zmod3_four_two`, `giReducibleCount_zmod5_four_two` |
| [`Coverage.lean`](Papers/arxiv_2605_23120/Coverage.lean) | §7 (Table 1, Propositions 7.1–7.2) | `numCodes`, `pLCD`, `pGI`, `pInf`, `pFixedK`, `one_add_inv_mul_pInf_eq`, `tendsto_pLCD_atTop_min`, `tendsto_pGI_coverage`, `tendsto_pLCD_fixed_dim`, `tendsto_pGI_fixed_dim`, `tendsto_pGI_div_pLCD_fixed_dim`, `table_coverage_bounds` |
