# Optimization Geometrodynamics: Variational Reduction and Interaction Curvature (`arXiv:2607.06723`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zavier Li, *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature* (`arXiv:2607.06723`), in `namespace Papers.arxiv_2607_06723`.

All definitions, constructions, assumptions, lemmas, propositions, theorems, corollaries, and counterexamples across the compiled source (`main.tex`) are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conditional conjecture axioms. Sections 1–2, 9–10, and Appendix E of the source preprint contain introductory, related-work, discussion, reproducibility/broader-impact, and closest-comparison prose with no numbered mathematical claims.

## Formalization Notes

- **Paper**: *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature*
- **Author**: Zavier Li
- **Source**: `arXiv:2607.06723v2` (`https://arxiv.org/abs/2607.06723`)

## Source & Attribution

- **Title**: *Optimization Geometrodynamics: Variational Reduction and Interaction Curvature*
- **Author(s)**: Zavier Li
- **Copyright**: Copyright © 2026 Zavier Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.06723 (`arXiv:2607.06723`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers

- **Canonical shared carriers**: Built on `Mathlib` and `TauCeti` (`Matrix.PosDefMatrix`, `TauCeti.IsCATZeroSpace`, `Metric.catZeroProj`, `TauCeti.Manifold` Riemannian exponential/log/Jacobi fields, `Matrix.IsHermitian.expFDeriv_eigenbasis`, `Matrix.contDiffOn_cfc_log`, `Matrix.contDiffOn_rpow`) together with shared `PaperLib` foundations (`PaperLib.Geometry.Metric.Hadamard`, `PaperLib.Geometry.Riemannian.{PositiveDefiniteMetric,HessianComparison,IndexForm,ParallelTransport,SecondVariation}`, `PaperLib.LinearAlgebra.Matrix.SchurComplement`, `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`).

## Module Map

| File | Source Sections / Labels | Key Declarations (`Papers.arxiv_2607_06723.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_06723.lean` | Umbrella re-export | Publicly imports all 18 leaf modules (zero new declarations) |
| `VariationalReduction.lean` | §3, App. A.1–A.2 (`def:infimal-pushforward`, `thm:algebraic-reduction`, `ass:convex-fiber`, `thm:canonical-lift`) | `infPushforward`, `effectiveDomain`, `infPushforward_comp`, `infPushforward_add_comp`, `infPushforward_add_indicator`, `ConvexFiberRegularity`, `existsUnique_canonicalLift`, `canonicalLift`, `canonicalLift_smul`, `witnessConvexFiberRegularity` |
| `ResponseInteraction.lean` | §4.1–4.2, App. A.3–A.4 (`ass:smooth-reduction`, `thm:response-schur`, `thm:interaction-curvature`) | `SmoothStableReduction`, `minimizerSection`, `reducedEnergy`, `fderiv_minimizerSection_eq`, `fderiv_reducedEnergy_eq`, `secondDeriv_reducedEnergy_eq_schur`, `schurComplement_assoc`, `interactionCurvature_eq_neg_adjoint_inv_mul`, `concaveOn_reducedEnergy_of_affine` |
| `FactorialContrasts.lean` | §4.2, App. A.5 (`cor:factorial-contrast`, `eq:factorial-contrast`–`eq:pair-factorial-integral`) | `factorialContrast`, `mixedPartial`, `factorialContrast_eq_integral`, `factorialContrast_reducedEnergy_eq`, `pairFactorialContrast_eq_integral`, `not_commute_reduction_factorialContrast`, `minimizerSection_eq_of_fiber_const`, `factorialContrast_eq_zero_of_fiber_const` |
| `ResponseComplements.lean` | §4.2 complements, App. A.5 (`eq:nonaffine-interaction-curvature`, `eq:pair-factorial-integral`) | `invHessianSigmaOp`, `secondDerivU_eq_nonaffine`, `secondDerivU_reducedEnergy_comp_linear`, `pairFactorialContrast_reducedEnergy_eq`, `affine2D_smoothStableReduction`, `cancel_factorialContrast_eq_zero` |
| `SpdMetricGeometry.lean` | §5 (`DetOneSPD`), App. F.1 (`lem:airm-curvature-bound`) | `DetOneSPD`, `DetOneSPD.congrSL`, `DetOneSPD.geodesic`, `dist_exp_ge_frobNorm`, `instIsCATZeroSpacePosDefMatrix`, `instIsCATZeroSpaceDetOneSPD`, `airmCurvatureTensor_eq_posDefHadamard`, `airmSectionalCurvatureAt_eq_posDefHadamard`, `posDefHadamard_sectionalCurvature_bounds`, `detOneSPD_sectionalCurvature_bounds`, `witness_airmCurvature_neg_half_fin_two` |
| `HadamardComparison.lean` | §6 (`eq:hessian-comparison-factor`), App. F.1 (`lem:squared-distance-comparison`) | `psiMajorant`, `continuous_psiMajorant`, `strictMonoOn_psiMajorant`, `one_le_psiMajorant`, `squaredDistanceHessianComparison`, `strongConvexOn_half_dist_sq` |
| `CanonicalFiberEngine.lean` | §6.0, App. F.1 (`thm:canonical-fiber-engine`) | `firstReturnOneDimDescent`, `canonicalFiberSeq`, `canonicalFiberEngine`, `euclideanLine_sharpness_witness` |
| `SpdDistanceCalculus.lean` | §5, §6, App. B, F.1 (`detOneExp`, `eq:fiber-hessian-bounds`) | `slSymSubspace`, `detOneExp`, `detOneLog`, `detOneExpEquiv`, `contDiff_detOneExp`, `contDiffOn_detOneLog`, `whitenedExpFDerivEquiv`, `deriv2_halfDistSq_exp_zero`, `deriv2_halfDistSqCurve_bounds` |
| `BlockFiberCalculus.lean` | §5, §6, App. B, F.2 (`blockFiberObj`, `blockWhitenedResidual`, certificates) | `blockDiagSPD`, `blockFiberObj`, `blockWhitenedResidual`, `detOneGeodesicStep`, `deriv2_blockFiberObj_step_bounds`, `existsUnique_min_blockFiberObj`, `blockWhitenedResidual_eq_zero_iff`, `dist_le_frobNorm_blockWhitenedResidual`, `blockFiberObj_sub_min_bounds` |
| `ActionFrame.lean` | §5 (`eq:action-map-base`, `eq:action-coordinates`) | `actionMap`, `ActionBase`, `ActionSymSubspace`, `ActionFiber`, `isOpen_actionBase_symSubspace`, `ActionFrame`, `exists_actionFrame`, `ActionFrame.congrQ`, `ActionFrame.congrQ_geodesic` |
| `ActionBundle.lean` | §5, App. B, App. F.1 (`thm:action-bundle`, `eq:action-bundle-map`, `eq:global-action-product`, `lem:airm-curvature-bound`) | `coordM`–`coordR₀`, `actionBaseEquiv`, `actionBundleMap`, `actionBundleInv`, `actionBundleEquiv`, `contDiffOn_actionBundleChartForward`, `contDiff_actionBundleChartInv`, `actionFiber_isGeodesicallyConvex`, `isometry_actionBundleMap`, `actionBundle_half_dist_sq_eq_blockFiberObj`, `actionFiber_sectionalCurvature_bounds`, `witness_actionFiber_neg_half_fin_three` |
| `CanonicalController.lean` | §5, App. B (`thm:action-bundle`, `eq:canonical-controller`, `eq:controller-equivariance`, ref. congruence, normal eqn.) | `canonicalController`, `canonicalCost`, `actionHiddenMinimizer`, `canonicalLift_detOneAction_eq_canonicalController`, `canonicalController_mul_right`, `canonicalController_orthogonal_left`, `canonicalRefController`, `canonicalRefController_eq_congr_sqrt`, `actionWhitenedResidual`, `actionWhitenedResidual_eq_zero_iff_bundle`, `dist_bundle_canonicalController_le`, `actionFiberObj_sub_min_bounds` |
| `ControllerAnalyticity.lean` | §5, App. B Step 5 (`ContDiffOn ℝ ω` of $\Sigma_\star$, $s_A$, $\mathfrak{C}_A^2$) | `slFrobSubmodule`, `slFrobEquiv`, `actionBundleChartEnergy`, `actionBundleVertGrad`, `actionVertHessianEquiv`, `posDef_fderiv_actionBundleVertGrad`, `contDiffOn_actionHiddenMinimizer`, `contDiffOn_canonicalController`, `contDiffOn_canonicalCost_sq` |
| `ActionInteractionResponse.lean` | §4.3 (`eq:perturbed-action-fiber`, complement-frame covariance, `cor:action-interaction-response`, $D_B s_A$ chain rule) | `perturbedActionFiberObj`, `frameRotate`, `actionBundleMap_comp_orthogonal_frame`, `actionFiberObj_airm_hessian_ge_traceMetric`, `action_interaction_response`, `action_interaction_response_detOneSPD`, `fderiv_canonicalController_eq_chain`, `witness_action_interaction_response` |
| `ActionSolver.lean` | §6.1, App. F.1–F.2 (`prop:sharp-action-majorant`, `eq:residual-gradient-identity`, `thm:certified-action-solver`) | `sharp_action_majorant_witness`, `actionNegGrad`, `actionFiberObj_traceMetric_gradient`, `actionSolverD₀`, `actionSolverL₀`, `actionSolverQ₀`, `actionSolverChi₀`, `actionSolverSeq`, `actionSolverPSeq`, `certified_action_solver` |
| `ActiveReduction.lean` | §5.1–5.2, App. B.1 (`eq:active-controller`, `eq:active-controller-problem`, unconstrained SPD scale comparison) | `activeSubspace`, `finrank_activeSubspace_le`, `ActiveDecomposition`, `exists_activeDecomposition`, `reflectMatrix_conj_canonicalController`, `canonicalController_active_reduction`, `canonicalCost_sq_active_reduction`, `unconstrainedCanonicalController`, `unconstrainedCanonicalController_eq_active_add_proj`, `smul_posDef_notMem_unconstrainedActionFiber` |
| `ActiveInexactSolver.lean` | §6.2–6.3, App. F.3 (`cor:active-core-solver`, `eq:active-residual-splitting`, `eq:active-solver-update`, `eq:active-total-complexity`, `cor:inexact-action-solver`) | `ActiveAdaptedFrame`, `exists_activeAdaptedFrame`, `activeHiddenState`, `active_residual_splitting`, `activeSigmaASeq`, `activeBetaSeq`, `active_implicit_matvec`, `canonicalController_eq_of_active_s_zero`, `active_core_solver`, `inexactLhat₀`, `inexactCDelta`, `inexactQhat`, `inexactEta`, `inexactActionSolverSeq`, `inexact_action_solver` |
| `MultisecantRecovery.lean` | §7, App. F.4 (`eq:inverse-shape`–`eq:canonical-multisecant-update`, `thm:nested-multisecant`, 2D unknown-scale counterexample) | `inverseShapeScalar`, `inverseShapeMatrix`, `nestedFiber`, `multisecantSeq`, `nestedFiber_eq_singleton_of_rank_eq_sub_one`, `nestedFiber_infinite_of_rank_le_sub_two`, `block_identification_rounds`, `multisecantSeq_step_congr_actionSolver`, `nested_multisecant_recovery`, `twoDimHessian`, `unknown_scale_counterexample` |

## Verification Commands

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_06723'
lake exe axioms --module 'Papers.arxiv_2607_06723'
```
