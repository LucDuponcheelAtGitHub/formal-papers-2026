# Residual Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of BoostConv (`arXiv:2603.20749v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Residual Recombination Methods as Anderson-like Acceleration: An Algebraic Interpretation of BoostConv*
- **Author(s)**: Vincenzo Citro, Davide Palitta
- **Copyright**: Copyright © 2026 Vincenzo Citro, Davide Palitta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20749 (`arXiv:2603.20749v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all theoretical and algorithmic results in Sections 2 and 3 (and the linear-system specialization in Section 4.1) of `arXiv:2603.20749v2` on finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)` and real matrices `Matrix (Fin n) (Fin d) ℝ`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Section 4 reports empirical floating-point numerical experiments (Matrix Market linear system `fidap029`, finite-difference 1D Burgers' equation, and `Nek5000` spectral-element Navier–Stokes simulations); the theoretical linear-system identities in Section 4.1 are formalized, while empirical floating-point numerical experiments and MATLAB code benchmarks are out of scope.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source Section (`main.tex`, `arXiv:2603.20749v2`) | Lean Module | Key Formalized Results |
| :--- | :--- | :--- |
| §2.1 Anderson acceleration (`eq:anderson_it`, lines 312–340) | `Papers/arxiv-2603.20749/Defs.lean`, `AndersonAndLinear.lean` | `andersonGamma`, `andersonAccelStep`, `isLeastSquaresSol_andersonGamma`, `andersonGamma_eq_normal_of_injective`, `andersonAccelStep_eq_andersonStep`, `stabilizedAndersonStep`, `stabilizedAndersonStep_eq_normal_of_injective` |
| §2.2 Plain `BoostConv` (`eq:iteration2`–`eq:selection_ck`, lines 345–411) | `Papers/arxiv-2603.20749/Defs.lean`, `AndersonAndLinear.lean` | `BoostConvState`, `boostConvInit`, `boostConvStep`, `boostConvRun`, `boostConvRun_colCount`, `boostConvRun_eq_def_W_V`, `boostConvStep_c_min_norm`, `boostConvPeriodicRun`, `boostConvPeriodicRun_period_two_witness` |
| §3 `BoostConv` as Anderson-like acceleration (`eq:fixedpoint_boostconv1`–`eq:fixedpoint_boostconv2`, lines 417–495) | `Papers/arxiv-2603.20749/BroydenEquivalence.lean`, `AndersonAndLinear.lean` | `boostConv_step_eq_fixedpoint1`, `boostConvRun_V_eq_deltaF`, `mul_boostConvRun_W`, `boostConv_step_eq_broyden`, `broydenUpdate_mul_right_of_injective`, `broydenUpdate_sub_mulVec_of_transpose_mulVec_eq_zero`, `broydenUpdate_unique_of_injective`, `frobNorm_broydenUpdate_sub_le`, `boostConv_step_eq_multisecant_of_isUnit`, `boostConv_step_eq_andersonAccelStep`, `boostConvRun_eq_andersonStep_of_neg_smul_one`, `isLeastSquaresSol_mul_iff_of_transpose_mul_eq_smul`, `transpose_mul_self_eq_pos_smul_one_iff_exists_nonzero_smul_unitaryGroup`, `boostConv_ne_preconditioned_anderson_counterexample`, `boostConv_ne_preconditioned_anderson_iterates_counterexample`, `preconditioned_problem_not_equiv_of_not_isUnit` |
| §3.1 Robust `BoostConv` (`alg:stabilizedBoostConv`, `remark_stabilizedBoost`, lines 498–608) | `Papers/arxiv-2603.20749/Defs.lean`, `GivensDowndating.lean`, `RobustBoostConv.lean` | `givensDowndateRot`, `downdateR`, `downdateQ`, `downdateQ_mul_downdateR`, `le_downdateR_diag`, `norm_col_downdateR`, `RobustBoostConvState`, `robustBoostConvRun`, `robustBoostConvRun_invariants`, `robustBoostConvRun_angle_R`, `robustBoostConvRun_one_of_ne`, `robustBoostConvStep_deltaX_deltaF`, `robustBoostConv_step_eq_stabilized`, `robustBoostConv_broydenUpdate_mul_deltaFIndexed`, `robustBoostConv_broydenUpdate_no_change`, `robustBoostConv_broydenUpdate_min_frobNorm` |
| §3.2 Convergence properties (`Assumption`, `lemma5.6`, `lemma_kappa`, `lemma5.7`, `Theorem_conv`, lines 611–842) | `Papers/arxiv-2603.20749/Defs.lean`, `Convergence.lean`, `Main.lean`, `Nonvacuity.lean` | `IsBoostConvRegular`, `colNormDiag`, `colNormalize`, `barKappa`, `lipschitz_residual_sub_fderiv`, `exists_ball_bilipschitz_of_regular`, `lemma5_6_indexed`, `lemma5_6`, `lemma_kappa`, `diag_one_sub_frobeniusCondNumber_vs_colNormalize`, `tendsto_diag_one_sub_frobeniusCondNumber_atTop`, `lemma5_7_identity`, `lemma5_7_frob_bound`, `lemma5_7_opNorm_bound`, `lemma5_7_opNorm_bound_barKappa`, `theorem_conv`, `isUnit_of_contraction_remark`, `robustBoostConvRun_frobCond_colNormalize_le`, `robustBoostConvRun_linear_convergence`, `robustBoostConvRun_isUnit_B`, `preconditioned_condition_comparison`, `theorem_conv_nonvacuous_example`, `robustBoostConvRun_nonvacuous_contraction` |
| §4.1 Linear problem (`subsec:linear`, lines 849–869) | `Papers/arxiv-2603.20749/AndersonAndLinear.lean` | `basicStep_linear`, `boostConvRun_richardson_eq_andersonAccelStep` |
