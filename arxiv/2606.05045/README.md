# Learning Control-Affine Reduced-Order Models via Autoencoders (`arXiv:2606.05045v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, and proofs in
Ali Mjalled and Martin Mönnigmann, *"Learning Control-Affine Reduced-Order Models via
Autoencoders"* (`arXiv:2606.05045v1`).

## Formalization Notes

Paper: Ali Mjalled and Martin Mönnigmann, *"Learning Control-Affine Reduced-Order Models via
Autoencoders"*, `arXiv:2606.05045v1` (`https://arxiv.org/abs/2606.05045`).

None.

## Source & Attribution

- **Title**: *Learning Control-Affine Reduced-Order Models via Autoencoders*
- **Author(s)**: Ali Mjalled, Martin Mönnigmann
- **Copyright**: Copyright © 2026 Ali Mjalled, Martin Mönnigmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.05045 (`arXiv:2606.05045v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, rollout recurrences, loss functionals, sequence-based state-space
operators, right-pseudoinverse characterizations, and all four propositions (Sections 2–5 of
`arXiv:2606.05045v1`) are formalized inside `namespace Papers.arxiv_2606_05045` and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems or conditional conjecture hypotheses.

Section 6 (*Numerical examples*: finite-difference 1D heat equation simulations, Runge–Kutta 2D
boxed-ball video simulations, neural-network training runs, and empirical RMSE / PID tracking
tables and figures) consists of numerical experiments rather than mathematical theorems and lies
outside the formalized theorem scope; autonomous latent equilibrium fixed points
($\tilde{\mathbf{z}}^* = \mathbf{a}(\tilde{\mathbf{z}}^*)$) discussed in Section 6.2 are covered
via `controlAffineStep_zero_eq_self_iff`.

## Module Map

| Module | Source Coverage (`Mjalled_ControlAffine_ROM.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_05045/Defs.lean` | Secs. 2–3 (`\label{sec:modeling}`, Eqs. `\label{eq:error}`–`\label{eq:rollouts-with-input-encoder}`) | `reconstructionError`, `aeLoss`, `latentRollout`, `decoupledLatentLoss`, `controlAffineStep`, `controlAffineRollout`, `latentConsistencyLoss`, `endToEndDynLoss`, `multiObjectiveLoss`, `controlAeLoss`, `controlAffineInputAeRollout`, `augmentedMultiObjectiveLoss` |
| `Papers/arxiv_2606_05045/LossConsistency.lean` | Sec. 3, Proposition 1 | `latentConsistencyLoss_eq_zero_iff`, `endToEndDynLoss_eq_zero_iff`, `endToEndDynLoss_eq_zero_of_latentConsistencyLoss_eq_zero`, `endToEndDynLoss_le_of_lipschitzWith`, `latentConsistencyLoss_eq_zero_iff_endToEndDynLoss_eq_zero_of_injective`, `not_forall_latentConsistencyLoss_eq_zero_of_endToEndDynLoss_eq_zero`, `prop_loss`, `exists_nondegenerate_endToEndDynLoss_eq_zero_and_latentConsistencyLoss_pos` |
| `Papers/arxiv_2606_05045/SequenceDynamics.lean` | Sec. 4 (`\label{sec:seq-based-affine}`, Eqs. `\label{eq:extended-state}`–`\label{eq:shifted}`, Proposition 2) | `extendedDim`, `assembleExtendedState`, `extractStateHistory`, `extractInputHistory`, `extractCurrentState`, `extendedStateAt`, `extendedShiftMatrix`, `extendedDrift`, `extendedInputMatrix`, `extendedOutputMatrix`, `extendedShiftMatrix_toEuclideanLin_assemble`, `extendedControlAffineStep_assemble`, `prop_seq_based_control_affine`, `seqExtendedRollout`, `seqControlAffineRollout`, `seqControlAffineInputAeRollout` |
| `Papers/arxiv_2606_05045/FeedbackLinearization.lean` | Sec. 5 (`\label{sec:FL}`, Proposition 3 `\label{prop:cond-FL}`) | `mul_pinv_eq_one_of_rank_eq`, `exists_right_inv_iff_rank_eq`, `pinv_eq_transpose_mul_inv_of_rank_eq`, `pinv_eq_inv_of_rank_eq`, `feedbackLinearizingLaw`, `prop_cond_FL`, `closedLoop_rollout_eq_controlTrajectory`, `isLeast_norm_feedbackLinearizingLaw`, `exists_ne_feedbackLinearizingLaw_of_lt`, `not_forall_exists_linearizing_input_of_lt`, `controlAffineInputAe_feedbackLinearization` |
| `Papers/arxiv_2606_05045/SequenceFeedbackLinearization.lean` | Sec. 5 (`\label{sec:FL}`, extended-state impossibility, Proposition 4 `\label{prop:cond-FL-extended}`) | `rank_extendedInputMatrix`, `not_exists_right_inv_extendedInputMatrix`, `fullState_linearization_forces_linear_feedback`, `not_exists_fullState_linearization_of_nonlinear_drift`, `extendedOutput`, `extendedOutput_extendedStep`, `extendedFeedbackLinearizingLaw`, `prop_cond_FL_extended`, `isLeast_norm_extendedFeedbackLinearizingLaw`, `extendedOutput_closedLoop_rollout_eq_controlTrajectory`, `extendedOutput_inputAe_feedbackLinearization` |
