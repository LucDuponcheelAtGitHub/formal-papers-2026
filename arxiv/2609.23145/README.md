# Local Bifurcations from Single-Mode Traveling Waves in the Filamentation Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, propositions, theorems, corollaries, examples, and
mathematical remarks in Yuri Cacchiò's preprint on the 1D periodic filamentation equation.

## Source & Attribution

- **Title**: *Local Bifurcations from Single-Mode Traveling Waves in the Filamentation Equation*
- **Author(s)**: Yuri Cacchiò
- **Copyright**: Copyright © 2026 Yuri Cacchiò (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23145 (`arXiv:2609.23145v1`, compiled `filamentation.tex`,
  arXiv `math.AP`, submitted 2026-09-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

All declarations in `Papers/arxiv_2609_23145/` live inside `namespace Papers.arxiv_2609_23145`.
The formalization builds directly on canonical shared carriers from `Mathlib`, `TauCeti`, and
`PaperLib`:

- Periodic Sobolev space `TauCeti.CircleSobolev s ℂ` (`TauCeti.Analysis.Sobolev.Circle.*`) for
  $H^s_+(\mathbb{T})$ and its closed real-coefficient subspace $X^s$.
- Conjugation and local cubic operators `TauCeti.PDE.circleConj` and `TauCeti.PDE.circleCubic`
  (`PaperLib.Analysis.PDE.SemiclassicalNLS.Propagator`).
- Discrete convolution $\ell^1 * \ell^2 \to \ell^2$ Young bounds `DiscreteConvolution`
  (`TauCeti.Analysis.Normed.Lp.DiscreteConvolution`).
- Fredholm operators `ContinuousLinearMap.IsFredholm` (`Mathlib.Analysis.Normed.Operator.Fredholm`
  and `TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index`).
- Real-analytic Crandall–Rabinowitz bifurcation along a smooth trivial curve
  `Bifurcation.exists_analyticOnNhd_crandallRabinowitz_along`
  (`PaperLib.Analysis.Bifurcation.RealAnalytic`).

## Module Structure & Source Correspondence

| Source section / label | Module | Key Lean declarations (`Papers.arxiv_2609_23145.*`) |
| :--- | :--- | :--- |
| §1.2, §1.5–§2 (`sub:the-equation`, `sub:bifurcation-problem`, `sec:functional`) | [Defs.lean](Papers/arxiv_2609_23145/Defs.lean) | `HPlus`, `Xs`, `homogNorm`, `realL2InnerXs`, `projPlus`, `lambdaOp`, `lambdaInvXs`, `waveSpeed`, `trivialWave`, `localCubicOp`, `blockMatrix`, `tailSymbol`, `quadPn`, `lambdaMinus`, `lambdaPlus`, `lambdaTail`, `lambdaInf` |
| §2 (`lem:null`, `prop:regularity`, `eq:cubic`) | [NullStructure.lean](Papers/arxiv_2609_23145/NullStructure.lean) | `nullSymbol_symm_id`, `nullTrilinearOp`, `norm_nullOp_le`, `norm_nullOp_sub_le`, `travelingWaveMap`, `analyticOnNhd_travelingWaveMap`, `travelingWaveMap_trivialWave`, `fourierCoeff_singularCubicIntegrand_eq_cubicOp` |
| §1.3, §2 (`eq:energy`, `rmk` variational space, Rellich–Kondrachov $W^{1/4,4}$) | [Variational.lean](Papers/arxiv_2609_23145/Variational.lean) | `variationalEnergy`, `gagliardoEnergyW14`, `w14NormPow4`, `isCompactOperator_inclusionXs`, `exists_w14NormPow4_le`, `exists_seq_compact_w14_circleSobolev`, `exists_seq_compact_w14_Xs`, `exists_variationalEnergy_le`, `travelingWaveMap_eq_zero_iff_eulerLagrange` |
| §3 (`lem:fourier-linear`, `prop:fredholm`, `rmk:pointwise-gap`) | [Linearization.lean](Papers/arxiv_2609_23145/Linearization.lean) | `linOp`, `linOpDeriv`, `fderiv_shiftedMap_spatial`, `deriv_linOp_apply`, `coeff_linOp_apply`, `linOp_blockVec`, `realL2InnerXs_linOp_symm`, `fredholm_of_blockSingular`, `fredholm_of_tailSingular`, `not_isClosed_range_of_tailLimitSymbol_eq_zero` |
| §4 (`lem:gap`, `lem:nonres`, `ex:k7`) | [Thresholds.lean](Papers/arxiv_2609_23145/Thresholds.lean) | `det_blockMatrix_eq_neg_sq_mul_quadPn`, `quadPn_eq_mul_roots`, `det_blockMatrix_ne_zero_of_omega_nonneg_of_pos`, `deriv_det_blockMatrix_lambdaMinus_ne_zero`, `deriv_det_blockMatrix_lambdaPlus_ne_zero`, `lambdaMinus_lt_lambdaTail_le_lt_lambdaInf_le_lambdaPlus`, `exists_tailGap_lambdaMinus`, `exists_tailGap_lambdaPlus`, `det_blockMatrix_ne_zero_of_not_isSquare_polyDetQInt`, `det_blockMatrix_seven_zero_eq_zero_iff` |
| §5, §4 (`def:nonres`, `thm:main`, `cor:square`, `prop:lambda-prime`, `ex:k7` kernel) | [LocalBifurcation.lean](Papers/arxiv_2609_23145/LocalBifurcation.lean) | `IsNonresonantCritical`, `HasLocalBifurcationBranch`, `isCrandallRabinowitzAt_of_blockKernel`, `local_bifurcation_branch_of_vec`, `local_bifurcation_branch`, `nonresonant_of_not_isSquare`, `local_bifurcation_branch_of_not_isSquare`, `deriv_param_eq_zero_of_branch`, `exists_nonresonant_witness_sigma_zero_k2_n1`, `ker_linOp_seven_zero` |
| §6, §1.4 (`prop:tail-bif`, `cor:k1`, `rmk:accumulation`, `rmk:spherical-n1`) | [TailBifurcations.lean](Papers/arxiv_2609_23145/TailBifurcations.lean) | `tail_bifurcation_branch`, `linOp_k1_sigma0_classification`, `isBifurcationPointAlong_lambdaInf`, `sphericalTwoModeFamily`, `travelingWaveMap_sphericalTwoModeFamily`, `isNonresonantCritical_lambdaMinus_one_one`, `isNonresonantCritical_lambdaPlus_one_one`, `spherical_n1_vertical_branch_eq`, `spherical_n1_lower_branch`, `spherical_n1_k2_classification`, `ker_linOp_lambdaInf_classification` |
| Root re-export | [arxiv-2609.23145.lean](Papers/arxiv_2609_23145/) | Publicly re-exports all seven submodules |

## Formalization Notes

None.
