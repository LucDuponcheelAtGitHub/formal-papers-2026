# Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions (`arXiv:2607.07206v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Zavier Li, *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions* (`arXiv:2607.07206v2`).

## Formalization Notes

None.

All compiled mathematical definitions, assumptions, lemmas, propositions, corollaries, and
theorems in Zavier Li, *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and
Identifiable Interventions* (`arXiv:2607.07206v2`) hold under standard domain and regularity
conventions and were formalized faithfully without statement modifications.

## Source & Attribution

- **Title**: *Causal Optimizer Interaction Calculus: Hidden Geometric Relaxation and Identifiable Interventions*
- **Author(s)**: Zavier Li
- **Copyright**: Copyright © 2026 Zavier Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07206 (`arXiv:2607.07206v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**:
  - **Section 3 & Section 4 (`thm:universal-interventional-calculus`, Appendices A.1–A.6)**: Pathwise history realizations, predictive equivalence and canonical behaviorally minimal quotient, lower-finite incidence completeness, experimental gauge dimension, passive impossibility, sharp Moore–Penrose quotient stability, fixed/adaptive/randomized noiseless query complexity, Boolean/graded complexity, out-of-sample prediction/falsification, and the non-dissipative 3-cycle counterexample.
  - **Section 5 (`ass:regular-relaxation`, `thm:reduction-induced-interaction`, `thm:readout-interaction-transfer`, `prop:reduction-mobius-noncommutation`, Appendices B.1–B.6)**: Sublevel inf-compactness, continuity and $C^r$ smoothness of unique minimizer sections in normed spaces and smooth manifolds, Schur-complement effective Hessian and hidden-reparameterization invariance, affine negative Gram curvature and nonsmooth concavity, multi-index Boolean integral representation and pairwise Möbius–Schur bridge, five-term observable readout transfer and Hilbert-functional update specialization, reduction–Möbius noncommutation and fiber-constant commutation, and the scalar quadratic and coupled adaptive diagonal-preconditioner analytical examples.
  - **Section 6 (`thm:projection-information-decision`, `cor:target-optimal-replication`, Appendices C.1–C.8)**: Precision-weighted convex projection duality, stability, and nesting; Gaussian quotient minimax risk and $\chi^2_r$ confidence law; residualized nuisance-block tests and exact misspecification decomposition; certified downstream linear transfer and action regret oracle; continuous A-optimal total and target-subspace replication (including the Boolean $(3 + 2\sqrt{2})^m$ risk law); and finite-group randomization super-uniformity.
  - **Section 7 & Appendix C.9 (`prop:full-spd-geometricization`, `cor:critical-boundary`, `prop:diagonal-expressivity`, `prop:bounded-diagonal-residual`, `prop:block-expressivity`, §7.2, Appendices C.9 & D)**: Full-SPD, diagonal, bounded-diagonal, and block-diagonal expressivity and closed-form residuals; critical-point boundary; compactness/convexity, nesting, dual specialization, and trajectory shadowing for restricted response classes; and the weighted Hoeffding concentration and $1 - 1/\sqrt{2}$ in-probability TGER limit for the analytic diagonal sign null.
  - **Section 8.1 & Section 8.5 (`eq:digits-hidden-energy`, Appendix E.1)**: Global strong-convexity relaxation bridge to `IsRegularHiddenRelaxation`, ridge logistic regression instantiation with additive convex interventions, Polyak–Łojasiewicz $(1 - \mu/L)^k$ objective-gap contraction under fixed-step gradient descent, and four-corner pair-effect tracking convergence to the integrated Schur curvature.
- **Empirical boundary**: Empirical benchmarks, dataset runs (digits, MNIST, Fashion-MNIST, CIFAR-10), Monte Carlo and bootstrap campaigns, neural-network trace audits, and numerical tables/plots in Sections 8.2–8.4, Section 8.6, and Appendices E.2–E.5 are software experiments outside the scope of mathematical formalization.

## Module Map

| Module | Source Coverage |
|:--- |:--- |
| `Papers/arxiv_2607_07206.lean` | Umbrella import re-exporting all 11 modules |
| `Papers/arxiv_2607_07206/Defs.lean` | Sections 3 & 7.2 core definitions (`eq:causal-response`, `eq:mobius-response`, `eq:observation-information`, `eq:restricted-response-class`, `eq:trajectory-residual-complexity`) |
| `Papers/arxiv_2607_07206/CausalRealization.lean` | Theorem 1(i)–(ii), Boolean/chain Möbius identities, 3-cycle counterexample (App. A.1–A.2) |
| `Papers/arxiv_2607_07206/ExperimentalGauge.lean` | Theorem 1(iii)–(vi), experimental gauge, quotient stability, query complexity, falsification (App. A.3–A.6) |
| `Papers/arxiv_2607_07206/GaussianInference.lean` | Theorem 4(i)–(iii), projection duality, Gaussian minimaxity, residualized block tests, misspecification (App. C.1–C.4) |
| `Papers/arxiv_2607_07206/OptimalReplication.lean` | Theorem 4(iv)–(v), Corollary 1, action oracle, A-optimal & target-optimal replication, randomization calibration (App. C.5–C.8) |
| `Papers/arxiv_2607_07206/HiddenRelaxation.lean` | Assumption 1, inf-compactness, normed/manifold $C^r$ minimizer smoothness, hidden-response law (App. B.1–B.2) |
| `Papers/arxiv_2607_07206/SchurInteraction.lean` | Theorem 2 Schur Hessian, hidden reparameterization invariance, affine Gram law, nonsmooth concavity, $(H,G)$ non-uniqueness (App. B.2–B.3) |
| `Papers/arxiv_2607_07206/MobiusBridge.lean` | Theorem 2 multi-index Boolean integral, pairwise Möbius–Schur bridge, sign-cancellation witness, four-corner bound (App. B.5) |
| `Papers/arxiv_2607_07206/ReadoutTransfer.lean` | Theorem 3 readout transfer, Proposition 1 noncommutation & fiber-constant commutation, analytical examples (App. B.4, B.6) |
| `Papers/arxiv_2607_07206/GeometricResponse.lean` | Propositions 2–5, Corollary 2, trajectory class compactness/shadowing, analytic diagonal sign null (Sec. 7, App. C.9, D) |
| `Papers/arxiv_2607_07206/StronglyConvexTracking.lean` | Strong-convexity relaxation bridge, ridge logistic instantiation, GD finite-response pair tracking (Sec. 8.1, 8.5, App. E.1) |

## Main Theorems

- **Theorem 1 (`thm:universal-interventional-calculus`)**: `Papers.arxiv_2607_07206.universal_interventional_calculus` (`ExperimentalGauge.lean`), combining minimal pathwise quotient (`CausalStepLaw.existsUnique_surjective_hom_predictiveQuotient`, `CausalStepLaw.nonempty_realizationEquiv_predictiveQuotient`), incidence uniqueness (`existsUnique_reconstructResponse_eq`), experimental gauge (`finrank_ker_incidenceObsEuclidean`), sharp quotient stability (`quotient_stability_incidenceObsEuclidean`, `quotient_stability_sharp_incidenceObsEuclidean`), exact randomized/adaptive complexity (`exactInterventionComplexity_eq_card`), and out-of-sample prediction/falsification (`existsUnique_effect_and_predict_of_full_rank`, `not_isEffectSupportedOn_of_heldOut_mismatch`).
- **Assumption 1 & Theorem 2 (`ass:regular-relaxation`, `thm:reduction-induced-interaction`)**: `IsRegularHiddenRelaxation`, `contMDiffOn_minimizer_manifold`, `IsRegularHiddenRelaxation.fderiv_minimizer` (`HiddenRelaxation.lean`); `IsRegularHiddenRelaxation.fderiv2_reducedEnergy_eq_schur`, `schurComplement_reparam_invariant`, `IsRegularHiddenRelaxation.interaction_curvature_nonpos`, `IsRegularHiddenRelaxation.coordDeriv2_reducedEnergy_affine` (`SchurInteraction.lean`); `IsRegularHiddenRelaxation.booleanEffect_reducedEnergy_eq_integral`, `IsRegularHiddenRelaxation.mobius_schur_bridge` (`MobiusBridge.lean`).
- **Theorem 3 & Proposition 1 (`thm:readout-interaction-transfer`, `prop:reduction-mobius-noncommutation`)**: `IsRegularHiddenRelaxation.coordDeriv2_minimizer`, `IsRegularHiddenRelaxation.coordDeriv2_readoutSection`, `IsRegularHiddenRelaxation.booleanEffect_readoutSection_pair`, `IsRegularHiddenRelaxation.map_booleanEffect_readoutSection_pair`, `prop_reduction_mobius_noncommutation`, `fiberConstant_reduction_commutes_booleanEffect`, `coupledEnergy_booleanEffect_pair`, `coupledUpdate_coord0_booleanEffect_pair` (`ReadoutTransfer.lean`).
- **Theorem 4 & Corollary 1 (`thm:projection-information-decision`, `cor:target-optimal-replication`)**: `projection_information_decision`, `targetOptimalRisk_le_targetReplicationRisk`, `measureReal_groupRandomizationPValue_le` (`OptimalReplication.lean`), built upon `iSup_precisionResidual_dual`, `minimax_lintegral_risk_eq_trace`, `map_quadForm_glsCanonicalEstimator_eq_chiSquared`, `map_norm_sq_whitenedResidualBlock_eq_noncentralChiSquared`, `misspecified_gls_mse_decomposition`, `map_norm_sq_whitenedOrthogonalResidual_eq_noncentralChiSquared` (`GaussianInference.lean`).
- **Propositions 2–5, Corollary 2 & Diagonal Sign Null**: `fullSPD_geometricization_iff`, `critical_boundary_not_geometric`, `diagonal_expressivity_iff`, `diagonalResidualSq_eq_sum`, `boundedDiagonalResidualSq_eq_sum_and_attained`, `block_expressivity_iff`, `restrictedResponseClass_nonempty_compact_convex`, `exists_accumOp_sub_le_of_closed_convex`, `measureReal_abs_sub_half_ge_le_exp_effectiveDim`, `tendsto_diagNull_signModel` (`GeometricResponse.lean`).
- **Sections 8.1 & 8.5 Strongly Convex Tracking**: `isRegularHiddenRelaxation_of_strongConvexOn`, `isRegularHiddenRelaxation_ridgeLogisticPerturbed`, `strongConvex_gd_gap_le`, `abs_booleanEffect_pair_gd_sub_le`, `abs_booleanEffect_pair_gd_sub_schur_le`, `ridgeLogisticPerturbed_gd_tracks_schur` (`StronglyConvexTracking.lean`).
