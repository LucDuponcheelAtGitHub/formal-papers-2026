# Variational and Majorization Principles in Lattice Reduction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory in *Variational and Majorization Principles in Lattice Reduction* (`arXiv:2604.27801`) by Javier Blanco-Romero and Florina Almenares Mendoza. All mathematical definitions, theorems, propositions, corollaries, remarks, asymptotic limits, calibration identities, and counterexamples in `main.tex` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Variational and Majorization Principles in Lattice Reduction*
- **Author(s)**: Javier Blanco-Romero, Florina Almenares Mendoza
- **Copyright**: Copyright © 2026 Javier Blanco-Romero, Florina Almenares Mendoza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.27801 (`arXiv:2604.27801v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

This formalization builds directly on canonical upstream mathematical objects rather than re-defining Gram–Schmidt orthogonalization, LLL reduction, or majorization from scratch:

- **Mathlib**: `InnerProductSpace.gramSchmidt`, `Matrix.gram`, `Antivary.card_mul_sum_le_sum_mul_sum` (Chebyshev's sum inequality), `StrictConvexOn` (`strictConvexOn_exp`, `strictConvexOn_rpow`, `Real.strictConcaveOn_rpow`, `Real.strictConcaveOn_negMulLog`), `Real.hasDerivAt_rpow_const`, `Real.exp_bound'`, and `Asymptotics.IsBigO`.
- **TauCeti**: `TauCeti.robinHood`, `TauCeti.prefixSum`, `Convex.robinHood_mem`, and Rado's theorem (`TauCeti.mem_convexHull_range_comp_perm_iff`).
- **CslibFrontier**: `InnerProductSpace.gramSchmidtCoeff`, `InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq`, `Cslib.Algorithms.LatticeReduction.IsSizeReduced`, `ExchangeCondAt`, `IsReduced`, `gramPrefixDet`, `potential`, `norm_sq_gramSchmidt_le_of_exchangeCondAt`, `gramSchmidt_swap_self`, and `gramPrefixDet_swap_of_lt`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_27801` and are re-exported by [Papers/arxiv_2604_27801.lean](Papers/arxiv_2604_27801/):

| Module | Contents |
| :--- | :--- |
| [Majorization.lean](Papers/arxiv_2604_27801/Majorization.lean) | T-transforms, T-transform and classical Marshall–Olkin–Arnold majorization, Schur-convexity, quadratic profile statistics, Shannon/Rényi/min-entropy (Remark 1), `Schur-K` partial sums (Appendix B, C.1) |
| [GramSchmidtProfile.lean](Papers/arxiv_2604_27801/GramSchmidtProfile.lean) | GSO squared norms and log-norm profiles (Definition 1), log-determinant conservation (Eq. (1)), LLL potential, exact adjacent-swap updates (Eqs. (2)–(3)), worst-case log-gap `c_δ` (Eqs. (4)–(5)), deep insertions, generalized Lovász condition (Definition 2), Yamaguchi–Yasuda GSO updates, SS-GG incremental score identity (Remark 4, Eq. (13)) |
| [PerSwapStructure.lean](Papers/arxiv_2604_27801/PerSwapStructure.lean) | Per-swap majorization (Theorem 1), sum-of-squares and variance decrease (Corollary 2), flat-profile minimality (Remark 2), variational GSA profile uniqueness (Proposition 1), anchored GSA score counterexample (Remark 3), variance dissipation identity and swap-count lower bound (Proposition 2) |
| [ScoresAndSelectors.lean](Papers/arxiv_2604_27801/ScoresAndSelectors.lean) | Lovász-compatible scores and differentiable necessary condition (Definition 6), two compatible families and weight-ordering sharpness (Proposition 3), separable instances, thermal family, SS-GG gradient uniqueness, Pot-DeepLLL, mixed family `f_{α,β}` (Corollary 3), small- and large-`α` thermal limits (Section 5.1), Thermal-Adaptive `q`-ary anchor (Section 5.3), ROI lower bound (Proposition 4), `Schur-K` non-compatibility (Appendix B, C.1), intended-domain Euclidean basis witnesses |

## Formalization Map

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_27801` |
| :--- | :--- |
| Definition 1, Eq. (1) (`main.tex:95-103`) | `gsoNormSq`, `gsoLogNorm`, `exp_two_mul_gsoLogNorm`, `sum_gsoLogNorm_eq_half_log_det_gram`, `sum_gsoLogNorm_eq_log_abs_det`, `lllPotential`, `basisPot`, `log_basisPot_eq_two_mul_lllPotential`, `lllPotential_swap_lt` |
| Eqs. (2)–(5) (`main.tex:110-128`) | `not_exchangeCondAt_iff_gsoNormSq_lt`, `gsoNormSq_swap_left`, `gsoNormSq_swap_right`, `gsoNormSq_swap_of_ne`, `gsoLogNorm_swap_sum_pair`, `worstCaseLogGap`, `IsReduced.gsoLogNorm_sub_le_worstCaseLogGap`, `not_exchangeCondAt_of_worstCaseLogGap_lt` |
| Definition 2 (`main.tex:146-153`) | `projTail`, `projTailNormSq`, `projTailNormSq_self`, `projTailNormSq_succ`, `IsGenLovaszAdmissible`, `isGenLovaszAdmissible_adj_iff`, `deepInsertPerm`, `deepInsertBasis` |
| Definitions 3–5 (`main.tex:160-176`) | `tTransform`, `IsTTransformStep`, `TTransformMajorizedBy`, `IsClassicalMajorizedBy`, `isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc`, `IsSchurConvex`, `IsStrictSchurConvex`, `IsSchurConcave`, `IsStrictSchurConcave`, `IsMOAStrictSchurConvex` |
| Theorem 1 (`main.tex:188-199`) | `per_swap_tTransform`, `per_swap_isTTransformStep`, `per_swap_majorization`, `per_swap_classicalMajorization` |
| Corollary 2 (`main.tex:268-271`) | `sum_sq_decrease_of_lovasz_swap`, `variance_decrease_of_lovasz_swap` |
| Remark 1 (`main.tex:286-289`) | `shannonEntropy_swap_gt_of_normalized_pos`, `renyiEntropy_swap_gt_of_normalized_pos`, `strictSchurConcave_swap_gt_of_normalized_pos`, `minEntropy_le_of_isTTransformStep`, `exists_isTTransformStep_minEntropy_eq_fin3` |
| Remark 2 (`main.tex:291-294`) | `flatProfile_min_sumSq` |
| Proposition 1 (`main.tex:298-312`) | `gsaProfile`, `sum_gsaProfile`, `gsaProfile_gap`, `gsaProfile_min_sumSq_of_nonneg`, `gsaProfile_unique_minimizer` |
| Remark 3 (`main.tex:340-343`) | `anchored_gsa_score_increases_on_valid_swap` |
| Proposition 2 (`main.tex:345-368`) | `relativeVariance`, `swapPreGap`, `swapHalfClosure`, `variance_dissipation_step`, `variance_dissipation_telescoping`, `swap_count_lower_bound_mul`, `swap_count_lower_bound` |
| Section 5.1 thermal family, limits & deep-insertion non-majorization (`main.tex:393-416`) | `thermalPotential`, `thermalLogScore`, `thermalDrop_sub_two_mul_sq_isBigO`, `thermalDrop_ranking_eventually_eq_variance`, `tendsto_thermalPotential_rpow_inv`, `exists_deepInsert_not_majorized` |
| Definition 6 (`main.tex:426-440`) | `IsLovaszCompatible`, `IsLovaszCompatible.swap_lt`, `IsLovaszCompatible.fderiv_single_le` |
| Proposition 3 (`main.tex:442-450`) | `IsStrictSchurConvex.isLovaszCompatible`, `IsMOAStrictSchurConvex.isLovaszCompatible`, `isLovaszCompatible_weighted_separable`, `not_isLovaszCompatible_affine_of_eq_weights`, `isLovaszCompatible_equal_weights_iff_strictConvexOn` |
| Corollary 3 (`main.tex:472-477`) | `isLovaszCompatible_separable_strictConvex`, `thermalLogScore_isLovaszCompatible`, `hasDerivAt_thermal_coord`, `thermalGradient_indep_iff_eq_one`, `potDeepLLLScore_isLovaszCompatible`, `mixedLogScore_isLovaszCompatible` |
| Remark 4, Eq. (13) (`main.tex:487-495`) | `gsoNormSq_deepInsertBasis_at`, `gsoNormSq_deepInsertBasis_mid`, `gsoNormSq_deepInsertBasis_two_pos`, `ssgg_deepInsert_drop_eq_sum` |
| Section 5.3 Thermal-Adaptive (`main.tex:505-531`) | `logNormSqMean`, `logNormSqStd`, `logNormSqCV`, `thermalAdaptiveAlpha`, `log_thermalGradient_ratio`, `thermalAdaptiveAlpha_qary_anchor`, `thermalAdaptive_isLovaszCompatible` |
| Proposition 4 (`main.tex:539-562`) | `roiEfficiency`, `equivalentWork`, `roi_lower_bound_of_le`, `roi_lower_bound`, `roi_ranking_eq_variance_of_const_depth` |
| Appendix B (C.1, `Schur-K`, `main.tex:796-798`) | `schurTopK`, `schurTopK_isSymmetric`, `schurTopK_isSchurConvex`, `schurTopK_not_isStrictSchurConvex`, `schurTopK_not_isLovaszCompatible` |
| Non-vacuity witnesses | `witness_theorem1_cor2_prop4`, `witness_prop3_gsa_strict_gap`, `witness_deepInsert_remark4_prop7` |

## Scope & Conventions

- **Scope**: Every mathematical definition, theorem, proposition, corollary, remark, asymptotic identity, calibration property, and analytical counterexample in `arXiv:2604.27801` is formalized and proved unconditionally under standard Lean axioms. Section 6, Appendix A, and the benchmark tables/figures in Appendix B report empirical C++/Python lattice-reduction measurements rather than formal mathematical theorems and are outside the scope of the Lean proof development.
- **Indexing convention**: Profiles in Lean are indexed by `Fin d` (0-based `i ∈ {0, …, d - 1}` corresponding to 1-based `i + 1 ∈ {1, …, d}`). Accordingly, adjacent indices `(k - 1, k)` are written as `(i, j)` with `(j : ℕ) = i + 1`, the Pot-DeepLLL weights `d - i + 1` appear as `d - i.val`, and the GSA profile arithmetic term `(d + 1 - 2 i) / 2` appears as `(d - 1 - 2 i.val) / 2`.
- **Non-degeneracy and division guards**: In Proposition 2 (`swap_count_lower_bound`) and Proposition 4 (`roi_lower_bound`), the divided lower bounds are explicitly guarded by strict positivity of the maximum single-step dissipation or ROI efficiency (established from at least one non-degenerate swap in Proposition 2 and from positive per-insertion variance drops in Proposition 4), alongside unconditional multiplicative forms (`swap_count_lower_bound_mul`, `roi_lower_bound_of_le`).
- **Majorization bridge**: Definitions 3–5 define majorization via finite chains of strict T-transforms (`TTransformMajorizedBy`). We also establish the exact equivalence with classical Marshall–Olkin–Arnold majorization on decreasing rearrangements (`isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc`), showing that every symmetric strictly Schur-convex function in the paper's sense coincides with classical strict Schur-convexity.
