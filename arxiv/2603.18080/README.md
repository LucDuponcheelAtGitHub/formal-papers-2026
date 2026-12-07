# Growing Alphabets in Canonical Shuffle Experiments (`arXiv:2603.18080v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`, `04__.tex`).

## Source & Attribution

- **Title**: *Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget Equivariant Design*
- **Author(s)**: Alex Shvets
- **Copyright**: Copyright © 2026 Alex Shvets (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18080 (`arXiv:2603.18080v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, numerical examples, and mathematical remarks from the compiled preprint (`arXiv:2603.18080v2`, Sections 2–12) are formalized inside namespace `Papers.arxiv_2603_18080` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, zero external megatheorems, and zero conditional conjecture assumptions.

One minor boundary discrepancy in Remark 11.4 (`d = 3` ordered-pair equality characterization) is documented with a counterexample theorem, sharp repair for all $d \ge 3$, and unchanged downstream bounds in [Formalization Notes](#formalization-notes).

## Module Map

Root export: [`Papers/arxiv_2603_18080.lean`](Papers/arxiv_2603_18080/) (`Papers.arxiv_2603_18080`).

| Module | Paper Section | Core Source Items & Main Lean Declarations |
| --- | --- | --- |
| [`Model.lean`](Papers/arxiv_2603_18080/Model.lean) | Sec. 2 | `SimplexSet`, `IsLDP`, `common_support_of_isLDP` (`lem:common-support`), `pairwiseLR`, `pairwiseChiSq`, `maxPairwiseChiSq`, `ValidHist`, `nullHistDist`, `altHistDist`, `oneSidedPrivacyCurve`, `twoSidedPrivacyCurve`, `gdpPrivacyCurve` |
| [`Compression.lean`](Papers/arxiv_2603_18080/Compression.lean) | Sec. 3 | `canonicalLR_eq_div` (`lem:canonical-LR`), `lrQuotientNullDist_eq_nullHistDist_lrQuotientChannel`, `compKernel_lrQuotient_lrBackwardKernel` (`thm:compression`), `lrPushforwardMeasure`, `oneSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq`, `twoSidedPrivacyCurve_eq_of_lrPushforwardMeasure_eq` (`cor:correct-invariant`) |
| [`ChiSquareBound.lean`](Papers/arxiv_2603_18080/ChiSquareBound.lean) | Sec. 4 | `bhatia_davis_variance_le`, `bhatia_davis_variance_eq_iff` (`lem:bhatia-davis`), `pairwiseChiSq_le_of_isLDP`, `pairwiseChiSq_eq_bound_iff_of_isLDP`, `pairwiseChiSq_eq_bound_iff_exists_partition` (`thm:chi2-bound`), `canonicalGaussianScale_le_of_isLDP`, `maxCanonicalGaussianScale_le_of_isLDP` (`cor:mu-bound`) |
| [`Obstruction.lean`](Papers/arxiv_2603_18080/Obstruction.lean) | Sec. 5 & Sec. 7 | `halfBlockChannel` (`def:half-block`), `pairwiseChiSq_halfBlockChannel`, `oneSidedPrivacyCurve_halfBlockChannel`, `oneSidedPrivacyCurve_halfBlockChannel_eq_grr_two` (`thm:half-block`), `grrChannel`, `tendsto_lrPushforwardMeasure_grrChannel`, `pairwiseChiSq_grrChannel` (`prop:grr`, `prop:hb-pole`), `interpHalfBlockChannel`, `tendsto_maxPairwiseChiSq_interpHalfBlockChannel`, `limsup_maxPairwiseChiSq_interpHalfBlockChannel` (`cor:interpolation`) |
| [`Dichotomy.lean`](Papers/arxiv_2603_18080/Dichotomy.lean) | Sec. 6 | `IsDiluting`, `IsPersistent`, `isPersistent_iff_not_isDiluting`, `classical_berry_esseen` (`lem:BE`), `kolmogorovDistToStdNormal_add_le` (`lem:bounded-perturb`), `abs_log_one_add_sub_add_sq_div_two_le` (`lem:log-remainder`), `isDiluting_iff_tendsto_lrPushforwardMeasure` (`thm:dichotomy`(i)), `isPersistent_iff_exists_subseq_tendsto_ne_dirac` (`thm:dichotomy`(ii)), `exists_chiSq_ge_of_isPersistent` (`thm:dichotomy`(iv)) |
| [`ScoreCLT.lean`](Papers/arxiv_2603_18080/ScoreCLT.lean) | Sec. 6 | `kolmogorovDistToStdNormal_canonicalStdScore_null_le`, `tendstoInDistribution_canonicalStdScore_null`, `kolmogorovDistToStdNormal_canonicalStdScore_sub_alt_le`, `tendstoInDistribution_canonicalStdScore_sub_alt` (`thm:dichotomy`(iii) null/alt CLTs) |
| [`AsymptoticGDP.lean`](Papers/arxiv_2603_18080/AsymptoticGDP.lean) | Sec. 6 | `sum_nullHistDist_mul_centered_sq`, `tendstoInDistribution_canonicalLogLR_null`, `tendstoInDistribution_canonicalLogLR_alt`, `binaryLeCamDist`, `tendsto_binaryLeCamDist_gaussianShift`, `tendsto_abs_oneSidedPrivacyCurve_sub_gdpPrivacyCurve` (`thm:dichotomy`(iii) LAN & asymptotic GDP) |
| [`PrivacyDecay.lean`](Papers/arxiv_2603_18080/PrivacyDecay.lean) | Sec. 6 | `sSup_oneSidedPrivacyCurve_null_alt_le`, `sSup_oneSidedPrivacyCurve_alt_null_le`, `tendsto_sSup_twoSidedPrivacyCurve_of_isDiluting` (`thm:dichotomy`(v)), `sSup_twoSidedPrivacyCurve_le_finite_n_cert`, `cor_finite_n_cert` (`cor:finite-n-cert`), `DichotomyConclusions`, `theorem_dichotomy` (`thm:dichotomy`), `dichotomy_grrChannel_diluting`, `dichotomy_halfBlockChannel_persistent` |
| [`MultinomialFisher.lean`](Papers/arxiv_2603_18080/MultinomialFisher.lean) | Sec. 8 | `marginalOutputDist`, `iidTupleDist`, `iidHistDist`, `histRisk`, `tangentSubspace`, `tangentProj`, `channelFisherMatrix`, `posSemidef_channelFisherMatrix`, `LocallyUnbiasedAt` |
| [`NearVertexCR.lean`](Papers/arxiv_2603_18080/NearVertexCR.lean) | Sec. 8 | `nearVertexParam`, `helmertMatrix`, `cramer_rao_tangent_matrix`, `nearVertex_cramer_rao` (`thm:near-vertex-cr`), `exists_locallyUnbiasedOnInterior_of_isChannelInjectiveOnTangent`, `local_minimax_lower_bound`, `local_minimax_lower_bound_sharp` (`cor:local-minimax`) |
| [`EstimationBounds.lean`](Papers/arxiv_2603_18080/EstimationBounds.lean) | Sec. 8 | `assouad_cube_lemma_measure`, `assouad_cube_lemma` (`lem:assouad-cube`), `assouadParam`, `chiSq_marginalOutputDist_assouadParam_le`, `finTvDist_iidHistDist_assouad_le`, `assouad_risk_lower_bound`, `assouad_minimax_lower_bound`, `assouad_minimax_lower_bound_of_isLDP` (`thm:assouad-risk`), `assouad_two_regime_minimax_lower_bound`, `assouad_two_regime_min_eq` (`cor:assouad-two-regime`), `exists_estimation_bounds_witness` |
| [`Symmetrization.lean`](Papers/arxiv_2603_18080/Symmetrization.lean) | Sec. 9 | `uniformParam`, `symmetrizedChannel`, `pairwiseChiSq_symmetrizedChannel`, `maxPairwiseChiSq_symmetrizedChannel_le`, `channelFisherMatrix_symmetrizedChannel_uniformParam`, `trace_inv_tangentFisher_symmetrizedChannel_le`, `symmetrization_reduction` (`thm:symmetrization`), `symmetrization_nonvacuous_fin3` |
| [`Thinning.lean`](Papers/arxiv_2603_18080/Thinning.lean) | Sec. 10 | `augGRRChannel`, `augGRREstimator` (`def:aug-grr`), `grrMixtureChannel`, `grrMixture_optimal_frontier`, `augGRRChannel_attains_optimal_low`, `augGRRChannel_attains_optimal_high` (`thm:grr-mixtures`), `corollary_aug_better` (`cor:aug-better`), `example_ten_four_d3`, `example_ten_four_d10` (`ex:aug-grr-numbers`), `nullRefinedAugGRR_invariance` (`rem:null-refinement`) |
| [`OrbitTemplates.lean`](Papers/arxiv_2603_18080/OrbitTemplates.lean) | Sec. 11 | `IsPermEquivariant`, `HasCommonSupport`, `permOrbitsFinset`, `orbitTemplate`, `orbitSignal`, `orbit_pairwiseChiSq_eq`, `orbitScoreCovMatrix_apply_eq`, `orbitProjectedEstimator_properties`, `orbit_single_slope_eq` (`prop:orbit-template`) |
| [`EquivariantOpt.lean`](Papers/arxiv_2603_18080/EquivariantOpt.lean) | Sec. 11 | `singGRRTemplate`, `twoLevelSignal`, `twoLevelBudget`, `twoLevel_slope_properties`, `fixedSecondMomentSlice`, `two_level_template_reduction` (`lem:two-level-template`), `tmplExcess_nonneg`, `tmplExcess_eq_zero_iff_perm_singGRRTemplate`, `template_slope_le_and_eq_iff` |
| [`EquivariantOptMain.lean`](Papers/arxiv_2603_18080/EquivariantOptMain.lean) | Sec. 11 | `equivariant_projected_risk_lower_bound`, `augGRRChannel_attains_equivariant_opt`, `equivariant_opt_risk_eq_iff`, `equivariant_opt_refinement_characterization` (`thm:equivariant-opt`), `OrderedPair`, `orderedPair_channel_template_and_invariants`, `orderedPair_slope_le_and_eq_iff`, `orderedPair_slope_eq_iff_four_le`, `orderedPair_d3_third_collapse` (`rem:ordered-pairs`) |
| [`SubsetSelection.lean`](Papers/arxiv_2603_18080/SubsetSelection.lean) | Sec. 12 | `SubsetAlphabet`, `subsetSelChannel`, `ssBudget`, `pairwiseChiSq_subsetSelChannel`, `maxPairwiseChiSq_subsetSelChannel`, `subsetSelEstimator`, `ssRisk`, `subsetSelEstimator_properties` |
| [`SubsetSelectionOpt.lean`](Papers/arxiv_2603_18080/SubsetSelectionOpt.lean) | Sec. 12 | `ssBudget_strictMonoOn`, `existsUnique_ssBudget_eq`, `ssMatchedLambda`, `ssMatchedRisk_one_eq_calibratedGRRRisk`, `hasDerivAt_ssMatchedLambda`, `hasDerivAt_ssMatchedRisk`, `ssMatchedRisk_strictMonoOn`, `theorem_ss_opt` (`thm:ss-opt`) |
| [`ThinnedSubsetSelection.lean`](Papers/arxiv_2603_18080/ThinnedSubsetSelection.lean) | Sec. 12 | `thinnedSubsetSelChannel`, `thinnedSubsetSelEstimator_properties`, `ssKappa_div_ssBudget`, `ssRatio_le_low_slope`, `rem_ss_thinned` (`rem:ss-thinned`) |

## Upstream Libraries Reused

- `PaperLib.InformationTheory.DifferentialPrivacy.Basic` (`IsDiscreteMarkovKernel`, `IsPureDP`, `IsProbDist`)
- `PaperLib.InformationTheory.KullbackLeibler.{Gaussian,ProductTotalVariation,DivergenceBounds,BinaryJeffreys}`
- `PaperLib.Probability.{PopoviciuVariance,ProbabilityMassFunction.Basic}`
- `PaperLib.Probability.CentralLimitTheorem.{BerryEsseen.Rate,PolyaSlutsky}`
- `PaperLib.Statistics.HighDimensional.MetricAssouad`
- `TauCeti.Probability.Distributions.Gaussian.Cdf`
- `TauCeti.MeasureTheory.Function.TendstoInDistribution`
- `TauCeti.InformationTheory.KullbackLeibler.Finite`
- `TauCeti.MeasureTheory.Measure.AbsolutelyContinuous`

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2603_18080'
```

## Formalization Notes

Source pin: `04__.tex` (`arXiv:2603.18080v2`).

### 1. Remark 11.4 (`rem:ordered-pairs`, `04__.tex:3086-3110`) — Missing `d = 3` equality case `u = v`

- **Source statement**: For an ordered-pair orbit template $a = (u, v, w, \dots, w)$ on $[d]$ ($d \ge 3$) with $u, v, w > 0$, $u + v + (d - 2)w = d$, and $S_{\mathrm{op}} > 0$, Remark 11.4 states:
  > *"Hence an ordered-pair orbit can only attain the optimal slope on the boundary $u = w$ or $v = w$, where it collapses to a refined GRR orbit."*
- **Discrepancy**: The equality characterization $u = w \lor v = w$ holds for all $d \ge 4$, where $d - 2 \ge 2$ forces the $d - 2$ copies of $w$ to match the minority coordinate of the singleton GRR template $a_\ast$. At $d = 3$, however, there is only $d - 2 = 1$ copy of $w$, so permuting the coordinates of $a_\ast$ by swapping the first and third entries places the elevated coordinate at $w$ and sets $u = v$ with $w / u = \sqrt{2}$, $u \ne w$, and $v \ne w$. This third branch also collapses to a refined GRR orbit and attains the exact optimal slope $1 / (3 + 2\sqrt{2})$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2603_18080.orderedPair_d3_third_collapse` in [`EquivariantOptMain.lean`](Papers/arxiv_2603_18080/EquivariantOptMain.lean) constructs $(u, v, w)$ from `singGRRTemplate 3` satisfying $0 < u, v, w$, $u + v + (3 - 2)w = 3$, $S_{\mathrm{op}} > 0$, and $S_{\mathrm{op}} / C_{\mathrm{op}} = 1 / (3 + 2\sqrt{2})$, while proving $u = v$, $u \ne w$, and $v \ne w$.
- **Sharp repair & downstream validity**:
  - **Repair for all $d \ge 3$**: `Papers.arxiv_2603_18080.orderedPair_slope_le_and_eq_iff` proves that equality holds if and only if $(u = w \lor v = w \lor (d = 3 \land u = v))$ and the template is a coordinate permutation of `singGRRTemplate d`.
  - **Exact statement for $d \ge 4$**: `Papers.arxiv_2603_18080.orderedPair_slope_eq_iff_four_le` recovers $u = w \lor v = w$ for every $d \ge 4$.
  - **Downstream claims**: The main conclusion of Remark 11.4 — that ordered-pair orbits never improve on augmented GRR in the low-budget regime ($S_{\mathrm{op}} / C_{\mathrm{op}} \le 1 / (d + 2\sqrt{d - 1})$) — holds for all $d \ge 3$ and is proved unconditionally in `Papers.arxiv_2603_18080.orderedPair_slope_le_and_eq_iff` and `Papers.arxiv_2603_18080.equivariant_projected_risk_lower_bound`.
