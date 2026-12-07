# Risk Reversal for Least Squares Estimators under Nested Convex Constraints (`arXiv:2601.16041v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Omar Al-Ghattas, *Risk reversal for least squares estimators under nested
convex constraints* (`arXiv:2601.16041v2`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Risk reversal for least squares estimators under nested convex constraints*
- **Author(s)**: Omar Al-Ghattas
- **Copyright**: Copyright © 2026 Omar Al-Ghattas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16041 (`arXiv:2601.16041v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, examples, lemmas, propositions, theorems, corollaries, and quantitative
remarks in `risk-reversal-combined.tex` (`arXiv:2601.16041v2`) are
formalized and proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Out-of-scope figures & discussion**: Numerical plots (Figures 2–3 and the worst-case risk plot
  in Section 2.2.3), schematic illustrations (Figures 1 and 4), the informal summary theorem in
  Section 1.4 (whose precise statements are formalized as Theorems 2.12 and 2.13), and the
  expository literature comparison to Chatterjee's risk characterization in Section 1.5.1 are
  visualizations and informal commentary rather than formal numbered claims.

## Section-to-Module Mapping

| Paper Section / Statement | Lean Module(s) | Main Declarations |
| :--- | :--- | :--- |
| Sec. 1.1: Gaussian sequence model (Eq. (1)) & multiple observations remark | [Defs.lean](Papers/arxiv_2601_16041/Defs.lean), [Counterexample.lean](Papers/arxiv_2601_16041/Counterexample.lean) | `lseRisk`, `lseRisk_eq_integral_of_hasLaw`, `lseRisk_sampleMean_eq` |
| Sec. 1.2: Running example & Figure 1 | [Defs.lean](Papers/arxiv_2601_16041/Defs.lean), [ExactRiskS.lean](Papers/arxiv_2601_16041/ExactRiskS.lean), [ExactRiskL.lean](Papers/arxiv_2601_16041/ExactRiskL.lean) | `v1`, `v2`, `v3`, `alphaC`, `thetaS`, `thetaL`, `thetaS_subset_thetaL` |
| Sec. 1.2: Theorem 1.1 (Eqs. (2)–(3)) | [Counterexample.lean](Papers/arxiv_2601_16041/Counterexample.lean) | `largeNoiseGap`, `counterexample_small_noise_diff`, `counterexample_small_noise_lt`, `counterexample_large_noise_diff`, `counterexample_large_noise_gt_of_lt_one`, `counterexample_large_noise_lt_of_gt_one`, `counterexample_at_one_limit_eq`, `counterexample_at_one_isLittleO`, `tendsto_mul_lseRisk_sub_at_one`, `counterexample_large_noise_lt_at_one`, `counterexample_main` |
| Sec. 1.3: Theorem 1.2 | [PolytopeExamples.lean](Papers/arxiv_2601_16041/PolytopeExamples.lean) | `worst_case_risk_reversal` |
| Sec. 2.1, Sec. 3.2 & App. C: Proposition 3.1, Theorem 2.1, interior remark, Corollary 2.2 | [SmallNoise.lean](Papers/arxiv_2601_16041/SmallNoise.lean) | `tendsto_convexProj_dirDeriv`, `tendsto_scaled_lse_L2`, `lseRisk_smallNoise_isLittleO`, `smallSigmaGeneral_boundary`, `smallSigmaGeneral_interior`, `statDim_mono_of_cone`, `no_risk_reversal_small_noise`, `isEquivalent_lseRisk_of_mem_interior`, `statDim_posTangentConeAt_thetaS`, `statDim_posTangentConeAt_thetaL`, `vanishingNoise_thetaS_risk`, `vanishingNoise_thetaL_risk`, `eventually_lseRisk_thetaS_lt_thetaL` |
| Sec. 2.2: Theorem 2.3 | [Defs.lean](Papers/arxiv_2601_16041/Defs.lean), [LargeNoise.lean](Papers/arxiv_2601_16041/LargeNoise.lean) | `exposedFace`, `limitingRisk`, `tendsto_convexProj_large_noise_of_ne_zero`, `large_sigma_projection_ae`, `large_sigma_projection_ae_of_hasLaw`, `tendsto_lseRisk_atTop`, `limitingRisk_eq_integral_uniformSphere` |
| Sec. 2.2.1: Exposed-face distance criterion, Corollary 2.4, Corollary 2.5, interior-point remark | [GeometricCriterion.lean](Papers/arxiv_2601_16041/GeometricCriterion.lean) | `exposedFaceDist`, `exposedFaceDist_eq_infDist`, `limitingRisk_sub_eq_integral_exposedFaceDist_sq`, `exposedFace_closedBall`, `limitingRisk_closedBall`, `limitingRisk_closedBall_lt`, `ellipse`, `zero_mem_interior_ellipse`, `exposedFace_ellipse`, `limitingRisk_ellipse_zero`, `limitingRisk_ellipse_reversal`, `eventually_lseRisk_ellipse_reversal` |
| Sec. 2.2.2: Lemma 2.6, Lemma 2.7, Corollary 2.8 | [LargeNoise.lean](Papers/arxiv_2601_16041/LargeNoise.lean), [PolytopeExamples.lean](Papers/arxiv_2601_16041/PolytopeExamples.lean) | `polytopeArgmax`, `polytope_supportFaceSet_ae_singleton`, `polytope_lse_tendsto_vertex_ae`, `polytope_argmax_prob_eq_normalCone`, `polytope_limitingRisk_eq_sum`, `limitingRisk_thetaX_eq`, `limitingRisk_thetaX_v1_of_mem_Icc`, `limitingRisk_thetaS_v1`, `limitingRisk_thetaL_v1`, `tendsto_lseRisk_thetaS_atTop`, `tendsto_lseRisk_thetaL_atTop`, `eventually_lseRisk_thetaL_lt_thetaS_of_lt_one`, `same_dimension_risk_reversal` |
| Sec. 2.2.3: Lemma 2.9, Theorem 2.10, Lemma 2.11, worst-case risk envelope remark | [LargeNoise.lean](Papers/arxiv_2601_16041/LargeNoise.lean), [PolytopeExamples.lean](Papers/arxiv_2601_16041/PolytopeExamples.lean) | `tendsto_sSup_abs_lseRisk_sub_limitingRisk`, `tendsto_sSup_lseRisk_atTop`, `finite_sigma_worst_case_reversal`, `sSup_limitingRisk_thetaX_eq_max`, `explicit_worst_case_risk_reversal` |
| Sec. 2.2.4: Radial location models, Student-`t` witness, Theorem 2.12, Theorem 2.13 | [RadialModels.lean](Papers/arxiv_2601_16041/RadialModels.lean) | `IsAdmissibleRadialProfile`, `radialMeasure`, `radialMeasure_map_sphereDirection`, `isAdmissibleRadialProfile_gaussian`, `isAdmissibleRadialProfile_studentT`, `radialMLE_eq_metricProj`, `radialRisk`, `limitingRadialRisk`, `tendsto_radialRisk_atTop`, `tendsto_sSup_abs_radialRisk_sub_limitingRadialRisk`, `radial_beta_eta`, `radial_worst_case_reversal_all_eta` |
| Appendix A: Owen's `T`-function & Proposition A.1 | [OwensT.lean](Papers/arxiv_2601_16041/OwensT.lean) | `owensT_eq_pdf_integral`, `tendsto_owensT_atTop_right_of_nonneg`, `tendsto_owensT_atTop_right`, `not_tendsto_owensT_atTop_right_of_neg`, `integral_gaussianPDFReal_mul_cdf_affine`, `integral_gaussianPDFReal_mul_cdf_mul`, `tendsto_owensTProp_rhs_zero`, `integral_mul_gaussianPDFReal_mul_gaussianPDFReal_affine` |
| Appendix A: 7-region partition, Theorem A.2, Theorem A.3 | [ExactRiskL.lean](Papers/arxiv_2601_16041/ExactRiskL.lean), [ExactRiskS.lean](Papers/arxiv_2601_16041/ExactRiskS.lean) | `projCoordL`, `regionA1`–`regionA23`, `lseRisk_thetaL_eq_sum_regionRiskL`, `lseRisk_thetaL_exact`, `convexProj_thetaS_eq`, `lseRisk_thetaS_general`, `lseRisk_thetaS_exact` |
| Appendix B: Lemmas B.1 & B.2 | [LargeNoise.lean](Papers/arxiv_2601_16041/LargeNoise.lean) | `hasLaw_ratio_uniformSphere_fin2`, `hasLaw_ratio_uniformSphere_fin2_cond_pos_snd`, `hasLaw_ratio_uniformSphere_fin2_cond_nonneg_fst`, `hasLaw_ratio_uniformSphere_fin2_cond_nonpos_fst` |
| Appendix D: Proposition D.1, `[-1, 1]^d` sharpness remark, Corollary D.2 | [QuantitativePolytopes.lean](Papers/arxiv_2601_16041/QuantitativePolytopes.lean) | `quantPolytopeConst`, `vertexMinSep`, `lseRisk_le_limitingRisk`, `quant_diverging_noise_polytope`, `exists_quant_diverging_noise_polytope`, `unitCube`, `lseRisk_unitCube_zero`, `limitingRisk_unitCube_zero`, `tendsto_mul_unitCube_risk_gap`, `unitCube_risk_gap_isEquivalent`, `quant_threshold_polytope` |

## Formalization Notes

None.
