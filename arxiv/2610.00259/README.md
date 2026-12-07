# Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ying Xie, *Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic* (`arXiv:2610.00259`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Derivative and multiplicity loci of elementary symmetric polynomials in positive characteristic*
- **Author(s)**: Ying Xie
- **Copyright**: Copyright © 2026 Ying Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00259 (`arXiv:2610.00259v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and concrete examples in `arXiv:2610.00259` (`main.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or `sorry`.

All declarations live in `namespace Papers.arxiv_2610_00259` and are stated directly on canonical polynomial, Zariski topology, Krull dimension, Jacobian, order-of-vanishing, localization, and module-length carriers (`MvPolynomial`, `MvPolynomial.esymm`, `MvPolynomial.pderiv`, `MvPolynomial.orderAt`, `TauCeti.jacobiMatrixAt`, `AlgebraicGeometry.affineZariskiTopology`, `AlgebraicGeometry.affineZariskiIrreducibleComponents`, `topologicalKrullDim`, `Localization.AtPrime`, `FractionRing`, `Module.length`, `Finpartition`, `padicValNat`).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| §1.2–§1.3 Notation, $L, Q, P_-, P_+$, $\partial_I$, $C_q(e_d)$, $Z_s(e_d)$, `orderAt`, partition & coordinate spaces | `Papers/arxiv_2610_00259/Defs.lean` | `paramL`, `paramQ`, `smallestPPowGe`, `smallestPPowGt`, `pderivFinset`, `taylor_esymm_eq_sum`, `derivIdeal`, `multIdeal`, `derivLocus`, `multLocus`, `mem_multLocus_iff_le_orderAt`, `partitionSpace`, `singleLargeBlockSpace`, `coordSubspace` |
| Zariski dimension & component-cover infrastructure | `Papers/arxiv_2610_00259/PartitionDim.lean` | `affineDim_partitionSpace`, `affineDim_coordSubspace`, `affineDim_singleLargeBlockSpace`, `mem_extremalComponents_iff_of_subset_iUnion_partitionSpace`, `affineDim_eq_of_subset_iUnion_partitionSpace`, `coordSubspace_subset_multLocus` |
| §2 First derivative & order-two loci: deletion identity, Lemma 2.1 (`lem:roots`), Lemma 2.2 (`lem:block`) | `Papers/arxiv_2610_00259/FirstOrder.lean` | `pderiv_esymm_eq_sum`, `card_image_le_of_mem_derivLocus_one`, `partitionSpace_subset_derivLocus_one_iff_charP`, `partitionSpace_subset_multLocus_two_iff_charP`, `exists_finpartition_modEq_one_iff`, `mem_extremalComponents_derivLocus_one_iff_charP`, `mem_extremalComponents_multLocus_two_iff_charP` |
| §3 Higher derivatives & multiplicity: Lemma 3.1 (`lem:oneblock`), Theorem 1.1 (`thm:dimensions`), Corollary 1.2 (`cor:criterion`) | `Papers/arxiv_2610_00259/HigherOrder.lean` | `card_image_le_of_mem_derivLocus`, `partitionSpace_subset_derivLocus_iff_charP`, `partitionSpace_subset_multLocus_iff_charP`, `exact_dimensions_derivLocus_charP`, `exact_dimensions_multLocus_charP`, `exact_dimensions_derivLocus_charZero`, `exact_dimensions_multLocus_charZero`, `order_two_criterion_derivLocus`, `order_two_criterion_multLocus` |
| §4.1 Coordinate local rings & Theorem 1.4 (`thm:local`) local ring isomorphisms and generic multiplicity $Q$ | `Papers/arxiv_2610_00259/LocalRings.lean` | `localRing_deriv_charP_le`, `localRing_deriv_charP_gt`, `localRing_mult_charP_le`, `localRing_mult_charP_gt`, `localRing_deriv_charZero`, `localRing_mult_charZero`, `length_localRing_deriv_charP_le`, `length_localRing_mult_charP_le` |
| §4.2 Hessian & Jacobian rank on extremal components | `Papers/arxiv_2610_00259/JacobianRank.lean` | `hessian_esymm_entry_eq`, `rank_hessian_esymm_on_partition`, `rank_jacobian_multLocus_two_on_partition`, `jacobian_derivLocus_singleLargeBlock_entry`, `rank_jacobian_derivLocus_on_singleLargeBlock`, `rank_jacobian_multLocus_on_singleLargeBlock` |
| §4.2 & Theorem 1.3 (`thm:components`) generic smoothness and multiplicity 1 | `Papers/arxiv_2610_00259/GenericSmoothness.lean` | `map_eq_maximalIdeal_of_jacobian_rank`, `localRing_deriv_one_extremal_equiv_field`, `length_localRing_deriv_one_extremal`, `localRing_mult_two_extremal_equiv_field`, `length_localRing_mult_two_extremal`, `localRing_deriv_extremal_equiv_field`, `length_localRing_deriv_extremal`, `localRing_mult_extremal_equiv_field`, `length_localRing_mult_extremal` |
| §5 Translation stabilizers, Frobenius normal form (`eq:normal`), Proposition 5.1 (`prop:stabilizer`), Corollary 5.2 (`cor:gradientfibers`) | `Papers/arxiv_2610_00259/TranslationStabilizer.lean` | `mem_translationStabilizer_iff_mem_zeroLocus_multIdeal`, `mem_translationStabilizer_iff_charP_le`, `mem_translationStabilizer_iff_charP_gt`, `mem_translationStabilizer_iff_charZero`, `multIdeal_top_eq_charP_le`, `multIdeal_top_eq_charP_gt`, `coordRing_multIdeal_top_equiv_charP_le`, `esymm_frobenius_normal_form`, `gradientFiberIdeal_eq_top_of_sum_ne_zero`, `gradientFiber_quotient_equiv`, `gradientFiberPoints_equiv` |
| §1.3–§1.4 component counts & memberships, §6 Orzel threshold comparison & concrete examples | `Papers/arxiv_2610_00259/Examples.lean` | `coordSubspace_mem_components_derivLocus_charP_le`, `coordSubspace_mem_components_multLocus_charP_le`, `coordSubspace_subset_extremalComponent_derivLocus_charP_gt`, `coordSubspace_subset_extremalComponent_multLocus_charP_gt`, `natCard_extremalComponents_derivLocus_charP`, `natCard_extremalComponents_multLocus_charP`, `example_p2_d2_n3_orzel_correction`, `example_p3_d3_n5_axis_multiplicity`, `example_prime_power_boundary` |
| Umbrella entry point | `Papers/arxiv_2610_00259.lean` | Re-exports all nine modules above |
