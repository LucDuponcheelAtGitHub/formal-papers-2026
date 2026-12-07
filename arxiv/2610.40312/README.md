# A Proof for Generalized Egalitarianism (`arXiv:2610.40312v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wei ShuAng, *A Proof for Generalized Egalitarianism* (`arXiv:2610.40312v1`).
Every definition, axiom, lemma, proposition, and theorem in the paper is formalized inside
`namespace Papers.arxiv_2610_40312` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Proof for Generalized Egalitarianism*
- **Author(s)**: Wei ShuAng
- **Copyright**: Copyright © 2026 Wei ShuAng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40312 (`arXiv:2610.40312v1`); arXiv econ.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2610.40312v1` (`LorenzRepresentation.tex`).
- **Coverage**: Formalizes Section 1 (Definitions 1–2, Axioms 1–6, and Theorem 1), Section 2 (singular weighted-integral primal counterexamples, horizontal-slice dual kernel representation, two-direction bump perturbations, Hessian rank contradiction, and constancy of weights under dual independence), Section 3 (continuous affine representation on convex subsets of $C([0, 1])$, reference-gap division Lemma 1, directional linear parts Proposition 1, second-order inverse Taylor expansion with uniform $C^1$ remainder Lemma 2, and bilinear compatibility Proposition 2), Section 4 (functional classification Lemma 3, boundary-layer endpoint exclusion Proposition 3, smooth-density area representation Proposition 4, and Theorem 1), and Appendices A, B, and C (Lemmas 4, 5, 6, 7, and 8), together with the converse verification that the Lorenz-area and Gini orderings satisfy Axioms 1–6 on $\mathcal{L}$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1.1, Defs. 1–2 & Axioms 1–5; Subsec. 3.2 carriers | `Papers/arxiv_2610_40312/Defs.lean` | `LorenzDomain`, `StrictLorenzDomain`, `InverseLorenzDomain`, `equalityCurve`, `lorenzArea`, `giniIndex`, `primalMixture`, `SmoothIcc`, `SmoothDirection`, `IsReferenceGap`, `IsCompletePreorderOnLorenz`, `SatisfiesPrimalIndependence`, `SatisfiesUniformContinuity`, `SatisfiesWeakLorenzDominance`, `SatisfiesNontriviality` |
| Section 1.1, Def. 2 & Axiom 6; Appendix A, Lemmas 4–6 | `Papers/arxiv_2610_40312/DomainInversion.lean` | `curveInv`, `dualMixture`, `SatisfiesDualIndependence`, `IsLorenzPreferenceRel`, `inversionHomeomorph`, `nontrivial_on_strictLorenzDomain_of_lorenzDomain`, `convexOn_of_isPiecewiseAffineOn_monotone_slopes`, `exists_affine_coords_on_open_convex` |
| Subsec. 3.2, Lemma 1; Appendix B, Lemma 7; Appendix C, Lemma 8 | `Papers/arxiv_2610_40312/SmoothApproximation.lean` | `parameter_integration`, `bernsteinCurve`, `bernsteinCurve_mem_lorenzDomain`, `norm_bernsteinCurve_sub_le_sInf`, `tendsto_bernsteinCurve`, `divRefGap`, `norm_divRefGap_le`, `refScaleConst_optimal` |
| Subsec. 3.4, Lemma 2 (part 1: domain, first derivatives & joint $C^\infty$) | `Papers/arxiv_2610_40312/InverseVariation.lean` | `deltaSlope`, `minSlope`, `invParamDomain`, `invParamDomain_of_ne_zero`, `invPerturb`, `abs_invPerturb_sub_le`, `invPerturb_mem_smoothIcc`, `derivIcc_invPerturb`, `hasDerivAt_invPerturb_param`, `contDiffOn_invPerturb_joint` |
| Subsec. 3.4, Lemma 2 (part 2: higher derivatives & $C^1$ remainder) | `Papers/arxiv_2610_40312/InverseTaylor.lean` | `invThirdParamDeriv`, `invMixedParamDeriv`, `normC1`, `invRemainder`, `invPerturb_eq_taylor`, `invRemainder_eq_integral`, `derivIcc_invRemainder_eq_integral`, `invRemainderConst`, `normC1_invRemainder_le` |
| Section 2.1–2.2 (singular weights & horizontal slices) | `Papers/arxiv_2610_40312/WeightedObstruction.lean` | `IsAdmissibleWeight`, `IsSingularWeight`, `weightedEval`, `weightedOrder`, `not_exists_lipschitz_weightedEval_of_isSingularWeight`, `not_representsOn_lorenzArea_of_isSingularWeight`, `isSingularWeight_singularPowerWeight`, `tailWeightKernel`, `weightedEval_eq_dualKernelIntegral` |
| Section 2.3–2.4 (two-bump Hessian obstruction & rigidity) | `Papers/arxiv_2610_40312/WeightedObstructionRigidity.lean` | `refInverseCurve`, `smoothIntervalBump`, `perturbedDualEval`, `hessianDetAtZero_eq_zero_of_affine_levelSets`, `hessianDetAtZero_perturbedDualEval_pos`, `const_weight_of_dualIndependence`, `not_satisfiesDualIndependence_of_isSingularWeight` |
| Subsec. 3.1 (convex affine representation & dual transport) | `Papers/arxiv_2610_40312/AffineRepresentation.lean` | `exists_continuous_affine_rep_on_convex`, `dualTransportRel`, `AffineReps`, `nonempty_affineReps`, `primalDualRep`, `primalDeficiency`, `dualDeficiency`, `primalDeficiency_eq_iff_dualDeficiency_eq`, `primalDeficiency_lt_iff_dualDeficiency_lt` |
| Subsec. 3.3, Proposition 1 (positive linear parts & normalized gaps) | `Papers/arxiv_2610_40312/PositiveLinearParts.lean` | `primalLinearPart`, `dualLinearPart`, `existsUnique_primalLinearPart`, `existsUnique_dualLinearPart`, `primalScale_pos`, `dualScale_pos`, `normPrimalFunctional`, `normDualFunctional`, `max_abs_normFunctionals_le`, `normPrimalGap`, `normDualGap` |
| Subsec. 4.1, Lemma 3 (classification of bilinear functionals) | `Papers/arxiv_2610_40312/FunctionalClassification.lean` | `IsNormalizedBilinearDirFunctional`, `areaDirFunctional`, `leftEndpointDirFunctional`, `rightEndpointDirFunctional`, `functional_classification`, `existsUnique_candidate_of_isNormalizedBilinearDirFunctional` |
| Subsec. 3.5, Proposition 2 (second-order compatibility) | `Papers/arxiv_2610_40312/BilinearCompatibility.lean` | `refTransferMap`, `max_abs_normFunctionals_invRemainder_le`, `max_abs_normFunctionals_invRemainder_le_symm`, `ConcaveSmoothDirection`, `normDualFunctional_eq_normPrimalFunctional`, `bilinear_compatibility`, `second_order_compatibility`, `isNormalizedBilinearDirFunctional_normPrimalFunctional` |
| Subsec. 4.2, Props. 3–4, Theorem 1 & converse satisfaction | `Papers/arxiv_2610_40312/MainTheorem.lean` | `boundaryLayerGap`, `leftBoundaryCurve`, `rightBoundaryCurve`, `endpoint_alternatives_excluded`, `all_curves_area_representation`, `lorenz_preference_iff_affine_area`, `direct_gini_characterization`, `isLorenzPreferenceRel_lorenzAreaOrder` |
| Umbrella export | `Papers/arxiv_2610_40312.lean` | Re-exports all modules of `Papers.arxiv_2610_40312` |
