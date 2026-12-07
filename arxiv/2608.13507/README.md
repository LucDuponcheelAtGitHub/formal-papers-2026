# Safety-Critical Control for Quadrotor UAVs via Decentralized Navigation Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems in *Safety-Critical Control for Quadrotor UAVs via Decentralized Navigation Functions* (`arXiv:2608.13507v1`).

## Source & Attribution

- **Title**: *Safety-Critical Control for Quadrotor UAVs via Decentralized Navigation Functions*
- **Author(s)**: Omayra Yago Nieto, Alexandre Anahory Simoes, Leonardo Colombo
- **Copyright**: Copyright © 2026 Omayra Yago Nieto, Alexandre Anahory Simoes, Leonardo Colombo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.13507 (`arXiv:2608.13507v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, lemmas, propositions, theorems, and corollaries in Sections II–IV of `arXiv:2608.13507v1` are formalized inside `namespace Papers.arxiv_2608_13507` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section V numerical trajectory plots and online GP hyperparameter simulations are reflected through concrete non-degenerate parameter and trajectory witnesses in `Witnesses.lean`.

## Module Map

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections II–IV Definitions | [`Defs.lean`](Papers/arxiv_2608_13507/Defs.lean) | `QuadrotorConfig`, `QuadrotorState`, `QuadrotorInput`, `QuadrotorParams`, `HasQuadrotorKinematics`, `HasQuadrotorDynamics`, `pairwiseSafety`, `hocbfPhi0`/`1`/`2`, `NavConfigSpace`, `IsDecentralizedNavFunction`, `diffeoNavPotential`, `navForce`, `desiredAccel`, `nominalThrust`, `attitudeTrackingError`, `angVelTrackingError`, `nominalTorque`, `HasGPForceBound`, `learnedHocbfPhi2`, `hocbfRobustnessMargin`, `aggQPFeasibleSet`, `IsAggregatedQPMinimizer` |
| Section II | [`QuadrotorDynamics.lean`](Papers/arxiv_2608_13507/QuadrotorDynamics.lean) | `exists_so3_rotAct_e3_eq`, `HasQuadrotorKinematics.hasDerivAt_thrustDir`, `HasQuadrotorDynamics.trans_eq`, `HasQuadrotorDynamics.rot_eq`, `hasDerivAt_pairwiseSafety`, `hasDerivAt_pairwiseSafetyDot`, `nonneg_of_hasDerivAt_ge_neg_extendedClassK`, `hocbf_forward_invariance`, `teamHighOrderSafeSet_forward_invariance` |
| Section III | [`NavigationControl.lean`](Papers/arxiv_2608_13507/NavigationControl.lean) | `diffeoNavPotential_nonneg`, `diffeoNavPotential_le_one`, `diffeoNavPotential_eq_zero_of_goal_inactive`, `isDecentralizedNavFunction_quadraticGoal`, `desiredAccel_rearrange`, `norm_desiredThrustDir`, `nominalThrust_rotAct_eq_proj`, `nominalTorque_equilibrium`, `norm_attitudeImplError_eq_sin_angle`, `sin_angle_le_norm_sub_of_unit`, `proposition_implementation_error` (Proposition 3.2), `proposition_implementation_error_navForce` |
| Section IV | [`RobustHOCBF.lean`](Papers/arxiv_2608_13507/RobustHOCBF.lean) | `lemma_robust_hocbf_deviation` (Lemma 4.2), `learnedHocbfPhi2_affine_in_thrust`, `convex_aggQPFeasibleSet`, `isCompact_aggQPFeasibleSet`, `strictConvexOn_aggQPObjective`, `aggQPMinimizer_unique`, `existsUnique_aggQPMinimizer` (Remark 4.3), `prob_teamGPConfidenceEvent_ge`, `theorem_probabilistic_safety` (Theorem 4.5), `corollary_minimal_intervention` (Corollary 4.6), `corollary_minimal_intervention_navForce` |
| Section V | [`Witnesses.lean`](Papers/arxiv_2608_13507/Witnesses.lean) | `isValidAttitude_benchmarkAttitude`, `exists_nondegenerate_implementation_error_witness`, `exists_nondegenerate_probabilistic_safety_witness` |
| Umbrella Export | [`../arxiv-2608.13507.lean`](Papers/arxiv_2608_13507/) | Public re-export of all paper modules |
