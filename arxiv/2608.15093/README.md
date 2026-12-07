# The Awareness Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving Operational Core

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Awareness Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving Operational Core*
- **Author(s)**: Seyyed Ahmad Edalatpanah
- **Copyright**: Copyright © 2026 Seyyed Ahmad Edalatpanah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15093 (`arXiv:2608.15093v1`); DOI: https://doi.org/10.22105/jfea.2026.582827.2294; Journal of Fuzzy Extension and Applications 7(2) (2026) 661-702
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, lemmas, propositions, theorems, numerical examples, and appendix diagnostics of `arXiv:2608.15093v1` (Sections 3–10 and Appendix A). All results are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

All declarations live inside `namespace Papers.arxiv_2608_15093` and are stated on canonical shared carriers from Mathlib and `PaperLib` (`unitInterval`, `OrderDual`, `DistribLattice`, `BoundedOrder`, `OrderIso`, `Homeomorph`, `AddCommMonoid`, `CommMonoid`, `FuzzySet.LFuzzySet`, `TNorm`, `SNorm`, and `SNorm.product`). Conceptual/philosophical principles and literature-comparison prose in Sections 1–2 and 11–12 contain no standalone formal theorems.

## Section-to-Module Map

| Paper Section | Lean Module | Key Results |
|:--- |:--- |:--- |
| Section 3 (ALA State Space & Operational Semantics) | `Papers/arxiv_2608_15093/StateSpace.lean` | `TypedALAState`, `ALAState`, `ALAAssessment`, `IsRoleFactorized`, `affineNormalizeOrderIso`, `typedAffineNormalizeOrderIso`, `TypedALAState.typed_product_lattice_inheritance`, `diagnostic_indistinguishability`, `IsConservativeContextModulation`, `IsAdmissibleElicitation` |
| Section 4 (The Cognitive Order) | `Papers/arxiv_2608_15093/CognitiveOrder.lean` | `orderAlignOrderIso`, `orderAlignHomeomorph`, `orderAlign_le_iff`, `ala_bounds`, `ala_isLUB_sup`, `ala_isGLB_inf`, `ala_bounded_distrib_lattice`, `ALAState.icompl`, `ALAState.icompl_icompl`, `not_monotone_icompl`, `not_antitone_icompl` |
| Section 5 (Scalar Projection as a Delayed Interface) | `Papers/arxiv_2608_15093/ScalarProjection.lean` | `rolewiseStandardize`, `IsBoundaryGrounded`, `IsWeaklyAdmissible`, `IsStrictlyAdmissible`, `openSimplex`, `weightedProj`, `isStrictlyAdmissible_weightedProj`, `responseAdjustedProj`, `isStrictlyAdmissible_responseAdjustedProj`, `balancedProj`, `isWeaklyAdmissible_pureValuationProj`, `not_isStrictlyAdmissible_pureValuationProj`, `order_unanimity_le`, `order_unanimity_lt`, `restraint_polarity_order`, `deriv_weightedProj_gamma` |
| Section 6 (Projection Equivalence and Non-Collapse) | `Papers/arxiv_2608_15093/NonCollapse.lean` | `ProjEquiv`, `equivalence_projEquiv`, `exists_compensatory_projEquiv`, `operational_fracturing_sup`, `operational_fracturing_inf`, `ala_non_collapse`, `IsLatticeCongruence`, `not_isLatticeCongruence_projEquiv`, `non_collapse_visual_example` |
| Section 7 (Structural Necessity of the ALA Triad) | `Papers/arxiv_2608_15093/StructuralNecessity.lean` | `InterpretiveRole`, `HasIndependentRoleVariability`, `hasIndependentRoleVariability_univ`, `IsRoleTransparentCoordRep`, `conditional_semantic_minimality`, `ala_triad_isRoleTransparentCoordRep`, `no_monotone_scalar_role_transparent`, `polarity_necessity_ala`, `polarity_necessity_general`, `derivable_fourth_coord_equiv`, `independent_fourth_coord_not_derivable` |
| Section 8 (Role-Preserving Arithmetic Operations) | `Papers/arxiv_2608_15093/Arithmetic.lean` | `hamacherTNorm`, `basic_S_H_ineq_chain`, `floorGuardedH`, `floorGuardedS`, `naryS`, `naryH`, `coe_naryS`, `inv_coe_naryH`, `alaAdd`, `alaMul`, `alaSMul`, `alaPow`, `alaAddCommMonoid`, `alaMulCommMonoid`, `commutative_monoids`, `arithmetic_order_compatibility` |
| Section 9 (Role-Preserving Aggregation and the Aggregation Envelope) | `Papers/arxiv_2608_15093/Aggregation.lean` | `alaWAM`, `alaWGM`, `alaWAM_closed_form`, `alaWGM_closed_form`, `alaWAM_idempotent`, `alaWGM_idempotent`, `alaWAM_mono`, `alaWGM_mono`, `scalar_envelope_inequality`, `aggregation_envelope`, `aggregationLatitude_nonneg`, `epsRegularize`, `weightedPowerMean_mem_envelope`, `aggregation_envelope_example` |
| Section 10 & Appendix A (Clinical Stress Test & Diagnostics) | `Papers/arxiv_2608_15093/Diagnostics.lean` | `bivariate_role_accounting_limitation`, `restraintFamilyProj`, `restraintFamilyProj_le_threshold_iff`, `clinical_stress_test_calibration`, `roleFactorized_context_perturbation`, `forall_weightedProj_eq_iff`, `equalizingWeights_nonempty_iff_incomparable`, `not_injective_deleteTheta`, `not_injective_deleteSigma`, `not_injective_deleteGamma` |
| Entrypoint | `Papers/arxiv_2608_15093.lean` | Public umbrella importing all eight modules |
