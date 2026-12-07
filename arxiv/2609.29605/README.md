# Formalization of `arXiv:2609.29605v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Puyu Zeng, *"A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed beta function is well defined"* (`arXiv:2609.29605v1`).

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks in `beta_summation_proof.tex` (`arXiv:2609.29605v1`) hold as stated and have been formalized under standard Lean axioms.

## Source & Attribution

- **Title**: *A summation rule for the four-coupling beta function of four-dimensional nonplanar Euclidean scalar $\varphi^{4}$ theory under factorial coefficient bounds, and a domain on which the summed beta function is well defined*
- **Author(s)**: Puyu Zeng
- **Copyright**: Copyright © 2026 Puyu Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29605 (`arXiv:2609.29605v1`); arXiv cond-mat.stat-mech (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: All formalizable definitions, lemmas, propositions, theorems, corollaries, and quantitative remarks in `beta_summation_proof.tex` (Sections 1–10 and Appendix A) are formalized inside `namespace Papers.arxiv_2609_29605`, together with explicit joint non-vacuity witnesses (`main_theorem_joint_witness` and `rgFlow_joint_witness`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.29605.lean` | Root export module | Re-exports all 15 paper modules |
| `Papers/arxiv-2609.29605/Elementary.lean` | Appendix A (`lem:stirling`–`lem:uniqueasy`) | `stirling_lower`, `stirling_upper`, `leastTerm_upper`, `weierstrass_convergence`, `cauchy_polydisc_ineq`, `flatness_smooth_global`, `unique_graded_asymptotic_expansion` |
| `Papers/arxiv-2609.29605/PrelimBase.lean` | Sections 1–2 (`hyp:H`, `def:admissible`, `lem:count`–`lem:tail`) | `IsAdmissibleCoeff`, `homogPartReal`, `AdmissibleParams`, `lambdaMajorant`, `gMajorant`, `extremalBeta` |
| `Papers/arxiv-2609.29605/Prelim.lean` | Sections 2–3 (`lem:tail`, `def:borel`, `prop:borel`) | `borelTransform`, `polydisc`, `borelTransform_analyticOnNhd`, `norm_borelTransform_le`, `singleAxisPoleBeta`, `borelTransform_polydisc_sharp` |
| `Papers/arxiv-2609.29605/RuleBase.lean` | Section 4 (`def:rule`, `lem:gauge`, `lem:gamma`) | `gauge`, `cutHeight`, `borelIntegrand`, `summationRule`, `poissonTailWeight`, `regularizedGamma_nat_le_min`, `regularizedUpperGamma_nat_le` |
| `Papers/arxiv-2609.29605/Rule.lean` | Section 4 (`prop:rule`, `rem:tradeoff`) | `abs_summationRule_le`, `hasSum_summationRule`, `summationRule_eq_poisson_expectation`, `summationRuleLinearMap`, `singleMonomialBeta`, `summationRule_singleMonomialBeta_ne` |
| `Papers/arxiv-2609.29605/RuleAndMaster.lean` | Sections 5–6 (`thm:master`, `cor:gevrey`, `thm:optimal`, `prop:domain`) | `master_error_bound`, `gevrey_remainder_bound`, `optimalOrder`, `optimal_truncation_bound`, `domain`, `one_loop_remainder_on_domain` |
| `Papers/arxiv-2609.29605/RegularityBase.lean` | Section 7.1 (`lem:cxgauge`, `rem:notoptimal`, complex gamma) | `complexPolydisc`, `complexGauge`, `complexCutHeight`, `norm_complexCutHeight_bounds_sharp`, `mul_norm_mul_norm_complexCutHeight_le_sharp`, `complexLowerGamma`, `sub_complexLowerGamma_eq_integral_Ioi` |
| `Papers/arxiv-2609.29605/Regularity.lean` | Section 7.2 (`prop:analytic`, `rem:notoptimal`) | `complexSummationNhd`, `complexSummationRule`, `analyticOnNhd_complexSummationRule_nhd`, `summationRule_analyticOnNhd`, `summationRule_analyticOnNhd_sharp` |
| `Papers/arxiv-2609.29605/RegularitySmooth.lean` | Sections 7.3–7.5 (`thm:cxmaster`, `thm:smooth`, `rem:hartogs`) | `complex_master_error_bound`, `summationRule_contDiff`, `partialDerivVec_summationRule_zero`, `not_analyticAt_summationRule_zero`, `not_exists_holomorphic_puncturedBall_asymptotic` |
| `Papers/arxiv-2609.29605/ConsistencyBase.lean` | Section 8 (`prop:borelcase`, `prop:convcase`, `prop:params`) | `classicalBorelSum`, `formalBetaSum`, `consistent_borel_summable`, `consistent_convergent`, `summationRule_param_indep_le` |
| `Papers/arxiv-2609.29605/Consistency.lean` | Sections 9.1–9.3 (`thm:divergence`, `thm:natural`, `cor:noborel`, `thm:nocanonical`) | `extremalBeta_diverges_everywhere`, `lacunarySeries_natural_boundary`, `no_borel_or_lateral_continuation`, `singleAxisPoleBeta_borel_diverges`, `admissibleNorm`, `no_canonical_linear_rule` |
| `Papers/arxiv-2609.29605/Optimality.lean` | Sections 9.4–9.5 (`thm:dichotomy`, `thm:defect`, `lem:rigid`) | `weightedRule`, `regularity_dichotomy`, `defectThreshold`, `defect_on_convergent_series`, `rigidity_on_ball` |
| `Papers/arxiv-2609.29605/OptimalityAmbiguity.lean` | Section 9.5 (`thm:ambiguity` = Theorem 1.2(vi)) | `lateralBorelPlus`, `lateralBorelMinus`, `ambiguityLowerFun`, `ambiguityUpperFun`, `no_rule_below_unit_exponent`, `rate_optimality_of_summationRule`, `sharp_ambiguity` |
| `Papers/arxiv-2609.29605/RGFlow.lean` | Section 10 (`prop:field`–`cor:amplify`) | `IsAdmissibleBetaVec`, `summationRuleVec`, `rgField_regularity_and_bounds`, `rgFlow_wellPosed`, `rgFlow_one_loop_confinement`, `rgFlowOf_stays_in_domain_on_Ioo`, `rgFlow_no_fixed_point_on_cone_sInf`, `rgFlow_non_amplification` |
| `Papers/arxiv-2609.29605/MainTheorem.lean` | `rem:ratelimit`, `rem:notoptimal`, `rem:poleshape`, `cor:amplify`, `thm:main`, witnesses | `rateLimitSup`, `sharpRateLimitSup`, `rem_ratelimit_numerical`, `rem_notoptimal_admissibility`, `rem_notoptimal_numerical`, `borelTransform_extremalBeta_diag`, `rgFlow_param_indep_non_amplification_general`, `main_theorem`, `main_theorem_joint_witness`, `rgFlow_joint_witness` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_29605'
```
