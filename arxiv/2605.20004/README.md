# Formalization of *A note on several inverse problems with generally random coefficients* (`arXiv:2605.20004`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on several inverse problems with generally random coefficients*
- **Author(s)**: Cătălin I. Cârstea
- **Copyright**: Copyright © 2026 Cătălin I. Cârstea (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.20004 (`arXiv:2605.20004v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, corollaries, identities,
and mathematical remarks from Cătălin I. Cârstea's preprint `arXiv:2605.20004`
(`stochastic_inverse_coefficients_draft_v27.tex`). All declarations
reside in `namespace Papers.arxiv_2605_20004` and are exported through the root module
`Papers.arxiv_2605_20004` (`Papers/arxiv_2605_20004.lean`).

## Main Results

| Source Item (`stochastic_inverse_coefficients_draft_v27.tex`) | Lean Declaration (`Papers.arxiv_2605_20004.*`) | Module |
| --- | --- | --- |
| Eq. (`eq:Alessandrini-q`, L150) | `schrodingerDN_sub_apply` | `DirichletToNeumann` |
| Eq. (`eq:DN-covariance-definition`, L161) | `dnCovarianceReal`, `dnCovarianceComplex` | `DirichletToNeumann` |
| Lemma 3.1 (`lem:radial-affine-family`, L182) | `radialPotential`, `exists_ball_analyticOnNhd_radialPotential`, `dnMap_radialPotential_harmonicPoly`, `dnMap_radialPotential_eq_sub_sq_smul` | `RadialDNCounterexamples` |
| Proposition 3.2 (`prop:radial-schrodinger-counterexample`, L252) | `radialSchrodPot1`, `radialSchrodPotMid`, `radialSchrodPot2`, `radialSchrodPot_pairwise_ne`, `radialSchrodPot_half_dnMap` | `RadialDNCounterexamples` |
| Corollary 3.3 (`cor:random-potential-mean-DN-deterministic`, L282) | `exists_twoValued_random_potential_mean_dn_eq_deterministic` | `RadialDNCounterexamples` |
| Corollary 3.4 (`cor:barycentric-DN-identities`, L295) | `barycentric_radialPotential_dnMap` | `RadialDNCounterexamples` |
| Theorem 3.5 (`thm:finite-DN-moments-not-enough`, L318) | `finite_dn_moments_counterexample`, `dnCovariance_eq_ne_mean_exists` | `FiniteDNMoments` |
| Proposition 3.6 (`prop:DN-Jensen-potential`, L401) | `weakOpExpectation_schrodingerDN_le`, `weakOpExpectation_schrodingerDN_eq_iff` | `JensenAndFullLaw` |
| Lemma 4.1 (`lem:countable-DN-representation`, L454) | `eq_of_forall_apply_dense_seq`, `sesquilinearPairing_eq_of_forall_apply_dense_seq`, `schrodingerDNCoordMap_eq_iff` | `BoundaryAndExpectation`, `JensenAndFullLaw` |
| Proposition 4.2 (`prop:injective-observable-law-coeff`, L477) | `law_eq_of_injective_measurable`, `law_eq_of_injective_measurable_single` | `BoundaryAndExpectation` |
| Corollary 4.3 (`cor:law-DN-determines-law-q`, L496) | `law_eq_of_schrodingerDNCoordMap_law_eq_on`, `law_eq_of_schrodingerDNCoordMap_law_eq`, `law_eq_of_conductivityDNCoordMap_law_eq_on`, `law_eq_of_conductivityDNCoordMap_law_eq` | `JensenAndFullLaw` |
| Proposition 5.1 (`prop:averaged-G-well-defined`, L544) | `averagedSchrodingerGreen`, `inner_averagedSchrodingerGreen_left`, `isSelfAdjoint_averagedSchrodingerGreen`, `inner_averagedSchrodingerGreen_self_pos`, `isInteriorClassicalPsiDO_averagedSchrodingerGreen`, `term_eq_integral_of_isInteriorClassicalPsiDO_averagedSchrodingerGreen`, `IsInteriorClassicalPsiDO.exists_sobolev_factor`, `IsInteriorClassicalPsiDO.exists_contDiff_apply_schwartz`, `interiorSymbolCoeff_averagedSchrodingerGreen` | `GreenOperators`, `InteriorTwoSidedSmoothing`, `GreenInteriorSymbols` |
| Proposition 5.2 (`prop:Green-Jensen`, L562) | `averagedSchrodingerGreen_jensen_le`, `averagedSchrodingerGreen_eq_iff_ae_eq` | `GreenOperators` |
| Proposition 5.3 (`prop:Green-mean-variance`, L589) | `pointwiseVarPotential`, `meanSmoothNonnegPotential_eq_neg_rpow_mul_interiorSymbolCoeff_sub`, `pointwiseVarPotential_eq_rpow_mul_interiorSymbolCoeff_sub`, `mean_and_pointwiseVar_eq_of_symbol_eq`, `mean_and_pointwiseVar_eq_of_averagedSchrodingerGreen_eq` | `SchrodingerGreenApplications` |
| Lemma 5.4 (`lem:Green-symbol-triangular`, L636) | `schrodLowerMonomialDeg_le`, `schrodLowerMonomialWord_length_le`, `interiorSymbolCoeff_schrodingerGreen_even_eq` | `SchrodingerGreenRecovery` |
| Lemma 5.5 (`lem:two-atom-jet-closure`, L687) | `twoAtomJet_module_eqOn_of_moments_eqOn`, `twoAtomJet_eq_of_moments_eqOn` | `JetAndMomentRecovery` |
| Proposition 5.6 (`prop:two-atom-Green-moments`, L769) | `twoAtomGreenOp`, `twoAtomMoment_eqOn_of_symbol_eq`, `twoAtomMeasure_eq_of_symbol_eq`, `twoAtomMeasure_eq_of_twoAtomGreenOp_eq` | `SchrodingerGreenApplications` |
| Corollary 5.7 (`cor:Green-rigidity-potential`, L817) | `twoAtomGreenOp_rigidity` | `SchrodingerGreenApplications` |
| Remark 5.8 (`rem:general-random-obstruction`, L835) | `interiorSymbolCoeff_schrodingerGreen_1d_six`, `general_random_green_moment_obstruction` | `SchrodingerGreenApplications` |
| Proposition 5.9 (`prop:finite-dimensional-Green-model`, L851) | `isUniformlyCNBoundedPotential_of_finiteDim`, `finiteDim_mvMoments_eq_of_symbol_eq`, `finiteDim_law_eq_of_symbol_eq`, `finiteDim_law_eq_of_averagedSchrodingerGreen_eq`, `exists_nondegenerate_finiteDim_green_model` | `SchrodingerGreenApplications` |
| Eq. (`eq:Alessandrini-gamma`, L921) | `conductivityDN_sub_apply` | `DirichletToNeumann` |
| Proposition A.1 (`prop:conductivity-DN-counterexample`, L963) | `condCounterexample1`, `condCounterexampleMid`, `condCounterexample2`, `condCounterexample_analytic`, `condCounterexample_pairwise_ne`, `condCounterexample_half_dnMap` | `ConductivityDNCounterexamples` |
| Corollary A.2 (`cor:random-conductivity-mean-DN-deterministic`, L1009) | `exists_twoValued_random_conductivity_mean_dn_eq_deterministic` | `ConductivityDNCounterexamples` |
| Remark A.3 (barycentric $n \ge 2$, L1030) | `barycentric_liouvilleConductivity_dnMap` | `ConductivityDNCounterexamples` |
| Remark A.4 (non-scaling, L1034) | `condCounterexample_eq_one_of_norm_eq_one`, `condCounterexample_not_posSMul` | `ConductivityDNCounterexamples` |
| Proposition B.1 (`prop:conductivity-principal-symbol`, L1068) | `isInteriorClassicalPsiDO_averagedConductivityGreen`, `term_eq_integral_of_isInteriorClassicalPsiDO_averagedConductivityGreen`, `meanInvConductivity_eq_rpow_mul_interiorSymbolCoeff_zero`, `interiorSymbolCoeff_averagedConductivityGreen_one_eq_gradient`, `meanInvConductivity_eq_of_averagedConductivityGreen_eq` | `InteriorTwoSidedSmoothing`, `GreenInteriorSymbols`, `ConductivityGreenRecovery` |
| Proposition B.2 (`prop:conductivity-first-invariant`, L1102) | `conductivityCovMatrix`, `posSemidef_conductivityCovMatrix`, `conductivityFirstInvariant`, `conductivityFirstInvariant_eq_integral_orthProjPerp`, `conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two`, `conductivityCovMatrix_eq_of_firstInvariant_eq`, `conductivityCovMatrix_eq_of_averagedConductivityGreen_eq` | `ConductivityGreenRecovery` |
| Corollary B.3 (`cor:conductivity-Green-rigidity`, L1210) | `conductivity_green_rigidity` | `ConductivityGreenRecovery` |
| Remark B.4 (scalar-multiple non-identifiability, L1244) | `averagedConductivityGreen_posSMul_eq_harmonicMean`, `averagedConductivityGreen_scalarMultiple_eq`, `exists_nondegenerate_scalarMultiple_indistinguishable_unitBall` | `GreenOperators`, `ConductivityGreenRecovery` |

## Module Structure

- **Spaces, traces, and probability foundations**: `SmoothOnClosure`, `BoundaryAndExpectation`,
  `JetAndMomentRecovery`, `CoefficientClasses`.
- **Dirichlet-to-Neumann maps, unique continuation, Jensen & full law**: `DirichletToNeumann`,
  `SmoothCoefficientDN`, `SchrodingerUniqueContinuation`, `RadialSphericalHarmonics`,
  `JensenAndFullLaw`.
- **Boundary counterexamples**: `RadialDNCounterexamples`, `ConductivityDNCounterexamples`,
  `FiniteDNMoments`.
- **Dirichlet Green's operators & localized interior classical symbol calculus**: `GreenOperators`,
  `InteriorSymbolCalculus`, `InteriorSmoothingAndUniqueness`, `InteriorLocalizedSymbols`,
  `InteriorTwoSidedSmoothing`, `DisjointSupportSmoothing`, `EllipticClassicalSymbols`,
  `DivSchrodSymbolicAction`, `EllipticParametrixSymbols`, `ParametrixTermsStructure`,
  `SeparatedSymbolBounds`, `UniformParametrixRemainder`, `UniformLeftInverseBound`,
  `UniformBorelParametrix`, `BorelWeakExpectation`, `InteriorParametrixBridge`,
  `UniformTwoSidedParametrix`, `DeterministicGreenSymbols`, `GreenInteriorSymbols`.
- **Green's operator symbol recovery & rigidity**: `SchrodingerGreenRecovery`,
  `SchrodingerGreenApplications`, `ConductivityGreenRecovery`.

## Formalization Notes

None.
