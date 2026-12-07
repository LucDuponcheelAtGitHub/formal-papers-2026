# Local Violation Certification for Linear Predict-Then-Optimize Pipelines

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ş. İlker Birbil and Wenhao Chi, *"Local Violation Certification for Linear Predict-Then-Optimize Pipelines"*, `arXiv:2608.04474v1` (2026).

## Formalization Notes

The notes below record one minor typographical discrepancy identified in the compiled LaTeX source of Ş. İlker Birbil and Wenhao Chi, *"Local Violation Certification for Linear Predict-Then-Optimize Pipelines"*, `arXiv:2608.04474v1`.

---

### 1. Sign of $d^*_\Sigma(x_0)$ in the Standardized Projection Restatement (Section 5.4)

- **Source location**: `arXiv:2608.04474v1`, Section 5.4, `main.tex` line 548 (contrasted with  at line 405,  at lines 558–562, and line 564).
- **Note**: Using the signed Mahalanobis distance definition $d^*_\Sigma(x_0) := (b_0 - a^\top x_0)/\sqrt{a^\top \Sigma a}$ from , the half-space violation event $T := a^\top X \ge b_0$ standardizes as
  $$\frac{T - a^\top x_0}{\sqrt{a^\top \Sigma a}} \ge \frac{b_0 - a^\top x_0}{\sqrt{a^\top \Sigma a}} = +d^*_\Sigma(x_0),$$
  matching  and line 564 ($(b_0 - a^\top x_0)/s = d^*_\Sigma(x_0)$). The passing prose restatement on line 548 instead writes $(T - a^\top x_0)/\sqrt{a^\top \Sigma a} \ge -d^*_\Sigma(x_0)$, reversing the sign on $d^*_\Sigma(x_0)$ (since $\mathbb{P}(Z \ge +d^*_\Sigma) = 1 - \Phi(d^*_\Sigma) = \Phi(-d^*_\Sigma)$). Whenever $x_0$ lies strictly on the safe side ($b_0 > a^\top x_0$, so $d^*_\Sigma(x_0) > 0$), taking $T = a^\top x_0$ satisfies $(T - a^\top x_0)/\sqrt{a^\top \Sigma a} = 0 \ge -d^*_\Sigma(x_0)$ while $T < b_0$.
- **Lean verification & amended statement**:
  - `Papers.arxiv_2608_04474.dispatch_negSignedDist_sign_counterexample` (`Papers/arxiv_2608_04474/EconomicDispatch.lean`): exhibits on the deployed 5-generator economic-dispatch pipeline (`dispatchX0`, `dispatchSigma`, `dispatcha`, `dispatchb0`, satisfying `nondegenerateVertexOptimal_dispatch`, `posDef_dispatchSigma`, and `dispatch_smallPerturbationCondition`) that $-d^*_\Sigma(x_0) \le (\langle a, x_0\rangle - \langle a, x_0\rangle)/s$ holds whereas $\neg (b_0 \le \langle a, x_0\rangle)$ ($55 < 74.5$).
  - `Papers.arxiv_2608_04474.mahalanobisSignedDist_le_iff` (`Papers/arxiv_2608_04474/DirectSampler.lean`): establishes the exact equivalence `b₀ ≤ t ↔ mahalanobisSignedDist Sigma x₀ a b₀ ≤ (t - ⟪a, x₀⟫) / mahalanobisStdDev Sigma a`.

## Source & Attribution

- **Title**: *Local Violation Certification for Linear Predict-Then-Optimize Pipelines*
- **Author(s)**: Ş. İlker Birbil, Wenhao Chi
- **Copyright**: Copyright © 2026 Ş. İlker Birbil, Wenhao Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04474 (`arXiv:2608.04474v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem, lemma, proposition, corollary, and concrete dispatch result in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2608_04474` and re-exported from `Papers.arxiv_2608_04474` (`Papers/arxiv_2608_04474.lean`).
- **Canonical carriers**: Definitions and theorems are stated on canonical `EuclideanSpace ℝ ι`, `Matrix`, `MeasureTheory.Measure`, `ProbabilityTheory.multivariateGaussian`, `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.truncatedNormalMeasure`, `TauCeti.Probability.uniformMeasure`, `EuclideanSpace.gaussianCondKernel`, `TauCeti.covMatrix`, `MeasureTheory.tvDist`, `LinearProgramming.IsUnrestrictedIneqPrimalOptimal`, `Matrix.matrixPolyhedron`, `TauCeti.IsConvexPolyhedron`, and `ProbabilityTheory.gaussianQ` carriers.
- **Mathematical scope**: Every compiled mathematical definition, assumption, lemma, proposition, theorem, corollary, worked example, algorithmic specification (`Algorithm 1`), and numerical application claim in Sections 2–7 and the Appendix of `arXiv:2608.04474v1` is formalized and proved, including the five-generator economic-dispatch certificate and tight-headroom multi-region overstatement example. Heuristic runtime/Monte-Carlo plots (`fig_complexity`, `fig_efficiency`) and coarse `2`–`3` decimal rounding in prose are represented by exact rational identities and certified open-interval bounds rather than empirical simulation runs.

## Module Structure

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2608_04474/Defs.lean` | Sections 2, 4 & 5 | `ptoDecision`, `violationIndicator`, `violationSet`, `violationRate`, `violationDistribution`, `affinePredictor`, `lpPrimalFeasible`, `lpPrimalOptimal`, `lpOptimalSol`, `basisMatrix`, `basicSolution`, `IsNondegenerateVertexOptimal`, `nonbasicConstraintMatrix`, `basisRegion`, `linearViolationSet`, `violationHalfspaceNormal`, `violationHalfspaceOffset`, `localInputDist`, `mahalanobisStdDev`, `mahalanobisMargin`, `mahalanobisSignedDist`, `stdNormalCDF`, `mostSensitiveDir`, `invMillsRatio` |
| `Papers/arxiv_2608_04474/Hardness.lean` | Section 3 (`thm:lower-bound`) | `sampleViolationFraction`, `integral_sampleViolationFraction_eq_violationRate`, `pow_one_sub_ge_exp_neg_two_mul`, `two_mul_lt_pow_one_sub`, `lower_bound_randomized`, `lower_bound_deterministic`, `lower_bound_estimator`, `sample_complexity_omega`, `sample_complexity_omega_randomized`, `local_lower_bound`, `local_sample_complexity_omega` |
| `Papers/arxiv_2608_04474/LinearGeometry.lean` | Section 4 (`ass:nondeg`, `ex:fairness`, `ex:robust`, `lem:local-affine`) | `activeConstraints`, `IsNondegenerateVertexOptimal.isUnit_basisMatrix`, `IsNondegenerateVertexOptimal.exists_strict_dual_multipliers`, `lpPrimalOptimal_basicSolution_iff_nonbasic_le`, `isConvexPolyhedron_basisRegion`, `IsNondegenerateVertexOptimal.mem_interior_basisRegion`, `local_affine_structure`, `exists_measurable_lpOptimalSol_of_nondegenerate`, `fairnessViolationSet`, `fairnessViolationSet_inter_basisRegion_eq`, `serviceLevelViolationSet`, `serviceLevelViolationSet_inter_basisRegion_eq` |
| `Papers/arxiv_2608_04474/LocalRate.lean` | Sections 5.1–5.3 (`eq:exit-prob`, `ass:small-sigma`, `prop:local-rate`, `tab:local-complexity`) | `map_affine_localInputDist`, `map_inner_localInputDist`, `localInputDist_real_halfspace_ge`, `facetNormal`, `facetOffset`, `nontrivialFacets`, `card_nontrivialFacets_le`, `minFacetMargin`, `localInputDist_compl_basisRegion_le_half_mul_exp`, `SmallPerturbationCondition`, `localInputDist_compl_basisRegion_le_of_smallPerturbation`, `local_violation_rate_approx`, `local_violation_rate_approx_isotropic`, `mahalanobisSignedDist_pos_iff_stdNormalCDF_lt_half`, `stdNormalCDF_neg_five_lt` |
| `Papers/arxiv_2608_04474/DirectSampler.lean` | Section 5.4 (`prop:local-sampler`, `eq:tv-refined`, `rem:whitening`, `alg:local-certificate`) | `samplerCondMean`, `samplerCondCov`, `posSemidef_samplerCondCov`, `mahalanobisSignedDist_le_iff`, `samplerCondKernel_eq_gaussianCondKernel`, `truncatedUpperQuantile`, `map_truncatedUpperQuantile_mahalanobis`, `directSamplerLaw`, `directSamplerLaw_eq_cond_halfspace`, `map_directSamplerStage2_cfcSqrt_eq_cond_halfspace`, `map_pi_directSamplerStage2_eq_pi_cond_halfspace`, `localCertificateStage1`, `tvDist_cond_le_of_symmDiff`, `directSamplerLaw_tvDist_le`, `exit_div_gaussianQ_le_exp_sq_gap`, `directSamplerLaw_tvDist_le_of_sq_margin_gap`, `map_unwhitenMap_directSamplerLaw` |
| `Papers/arxiv_2608_04474/Statistics.lean` | Section 5.5 & Appendix (`cor:statistics`, `eq:T-moments`) | `integral_id_truncatedUpperHalf`, `variance_id_truncatedUpperHalf`, `integral_id_condHalfspace`, `covMatrix_condHalfspace`, `posDef_covMatrix_condHalfspace`, `integral_linear_severity_condHalfspace`, `condHalfspace_real_linear_severity_ge`, `localRateClosedForm`, `hasGradientAt_localRateClosedForm`, `localRateClosedForm_add_le_mostSensitiveDir`, `closed_form_violation_statistics` |
| `Papers/arxiv_2608_04474/EconomicDispatch.lean` | Sections 6 & 7 (`sec:dispatch`, `eq:dispatch-cert`, `sec:discussion`) | `isDispatchEqOptimal_iff_lpPrimalOptimal`, `posDef_dispatchSigma`, `nondegenerateVertexOptimal_dispatch`, `dispatch_affine_piece`, `dispatch_nontrivialFacets_card`, `dispatch_mahalanobisSignedDist_mem_Ioo`, `dispatch_minFacetMargin_mem_Ioo`, `dispatch_smallPerturbationCondition`, `dispatch_violationRate_mem_Ioo`, `dispatch_directSampler_tvDist_le`, `dispatch_condMean_shift_mem_Ioo`, `dispatch_expectedSeverity_mem_Ioo`, `dispatch_gradient_ratio`, `dispatch_joint_nonvacuity`, `dispatch_negSignedDist_sign_counterexample`, `tightDispatch_overstatement` |
| `Papers/arxiv_2608_04474.lean` | Umbrella | Publicly re-exports all seven modules above |

## Source Notes

One minor sign typo in a Section 5.4 prose restatement (`main.tex` line 548 of `arXiv:2608.04474v1`) is documented with a concrete economic-dispatch witness in `## Formalization Notes`.
