# Fast Regularized Policy Mirror Descent with One-Step TD Updates (`arXiv:2609.39837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Qipei Chen, Wenye Li, Yule Sun, and Ke Wei,
*Fast Regularized Policy Mirror Descent with One-Step TD Updates* (`arXiv:2609.39837v1`).

## Source & Attribution

- **Title**: *Fast Regularized Policy Mirror Descent with One-Step TD Updates*
- **Author(s)**: Qipei Chen, Wenye Li, Yule Sun, Ke Wei
- **Copyright**: Copyright © 2026 Qipei Chen, Wenye Li, Yule Sun, Ke Wei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39837 (`arXiv:2609.39837v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, constructions, lemmas, propositions, theorems, corollaries, and the analytical
  two-state coordinate-weighting example from Sections 2–4 and Appendices A–B of
  `arXiv:2609.39837v1` are formalized in `namespace Papers.arxiv_2609_39837` and proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.
- Section 5 (`numerical_experiments.tex`, Figures 1–2) presents empirical numerical simulations on
  randomly generated 50-state, 10-action MDPs (plotted error trajectories without further formal
  theorems), and Section 6 (`conclusion.tex`) summarizes concluding remarks.

## Formalization Notes

None.

## Module Architecture

### Reusable Library Additions (`PaperLib/`)

- `PaperLib/Probability/MarkovChain/PrimitiveMixingExt.lean`: strict positivity of the stationary
  distribution of finite irreducible chains and quantitative exponential total-variation mixing for
  primitive chains, with sharpness witnesses on `Fin 2`.
- `PaperLib/Optimization/FirstOrder/SimplexMirror.lean`: simplex mirror maps, effective domain
  regularity, strong convexity with respect to $\ell_1$, simplex proximal/mirror-descent steps,
  three-point descent inequality, and trajectory-local Lipschitz bounds via vertex Bregman
  divergences.

### Paper Modules (`Papers/arxiv_2609_39837/`)

Re-exported through the umbrella `Papers/arxiv_2609_39837.lean`:

1. `RegularizedMDP.lean`: Tabular regularized MDP setting, Assumptions 2.1–2.4, Bellman operators
   (Lemma 2.1), performance difference lemma (Lemma 2.2), bounded values (Lemma 2.3), and the
   three-point descent inequality (Lemma 2.4).
2. `ExactTDPMDBasic.lean`: Algorithm 1 (exact coordinate-wise TD-PMD) and monotone decay of the
   negative Bellman violation (Lemma 3.1).
3. `ExactTDPMDResolvent.lean`: Resolvent comparison for coordinate-wise TD updates (Lemma 3.2).
4. `ExactTDPMD.lean`: Weighted Bellman-violation recursion (Lemma 3.3), global linear convergence
   (Theorem 3.4), pointwise $Q$-function convergence (Corollary 3.5), policy convergence under
   strong convexity (Corollary 3.6), and unregularized exact TD-PMD (Corollary 3.7).
5. `TwoStateExample.lean`: Two-state, two-action example proving exact $16^{-k}$ vs. $4^{-k}$
   value-gap decay and joint non-vacuity of the exact convergence theory.
6. `OffPolicyMarkov.lean`: Behavior-policy exploration and ergodicity (Assumption 4.1), stationary
   state and state-action distributions, exponential mixing, canonical trajectory measure,
   exponentially weighted output index $\widehat{K}$, and history filtration $\mathcal{H}_k$.
7. `OffPolicyIterates.lean`: Algorithm 2 (finite-batch off-policy TD-PMD), Assumption 4.2, and
   uniform boundedness of stochastic critic iterates (Lemma 4.2).
8. `OffPolicyBias.lean`: Trajectory-local regularity of policy and critic iterates (Lemma 4.3) and
   conditional bias of the batch stochastic critic error (Lemma 4.4).
9. `OffPolicyDecomposition.lean`: Behavior-weighted exact specialization (Corollary 4.1), weighted
   value-gap reduction (Lemma B.1), five-term signed critic-error decomposition (Lemma B.2), and
   bounds on the $C$- and $D$-drift terms (Lemmas B.3–B.4).
10. `OffPolicyOperatorDrift.lean`: Exponential batch weights, geometric mixing bound, and weighted
    operator-drift bound on the $E$-term (Lemma B.5).
11. `OffPolicyConvergence.lean`: Markov noise bound on the $F$-term (Lemma B.6), initial critic
    propagation bound, and the three-term expected value-gap bound (Theorem 4.5).
12. `OffPolicyComplexity.lean`: Prescribed stepsize $\eta_\epsilon$, outer iteration count
    $K_\epsilon$, batch length $B_\epsilon$, $\epsilon$-accuracy guarantee and explicit
    $\widetilde{\mathcal{O}}([(1 - \gamma)^5 \widetilde{\sigma}_b \epsilon]^{-1})$ transition
    complexity (Corollary 4.6), and a concrete two-state joint non-vacuity witness.

## Source-to-Lean Mapping

| Paper Label / Result | Lean Declaration (`Papers.arxiv_2609_39837.*`) | Module |
|---|---|---|
| Assumption 2.1 (`ass:normalization`) | `IsNormalizedReward` | `RegularizedMDP.lean` |
| Assumption 2.2 (`ass:h`) | `Optimization.IsSimplexMirror` | `SimplexMirror.lean` |
| Assumption 2.3 (`ass:strong-convexity`) | `Optimization.IsSimplexStrongConvex` | `SimplexMirror.lean` |
| Assumption 2.4 (`ass:policy-initialization`) | `IsPolicyInteriorDom` | `RegularizedMDP.lean` |
| Lemma 2.1 (`lem:Bellman-operators`) | `regBellmanOp_regPolicyValue`, `regPolicyValue_unique`, `regQBellmanOp_regPolicyQValue`, `regPolicyQValue_unique`, `regBellmanOp_mono`, `regQBellmanOp_mono`, `norm_regBellmanOp_sub_le`, `norm_regQBellmanOp_sub_le`, `contractingWith_regBellmanOp`, `contractingWith_regQBellmanOp`, `contractingWith_regOptBellmanOp`, `contractingWith_regOptQBellmanOp`, `regPolicyValue_le_regOptValue`, `regPolicyQValue_le_regOptQValue` | `RegularizedMDP.lean` |
| Lemma 2.2 (`lem:pdl`) | `performance_difference_eq_bellman`, `performance_difference_eq_q` | `RegularizedMDP.lean` |
| Lemma 2.3 (`lem:bounded_value`) | `abs_regPolicyValue_le`, `abs_regPolicyQValue_le`, `abs_regOptValue_le`, `abs_regOptQValue_le` | `RegularizedMDP.lean` |
| Lemma 2.4 (`lem:three-point-descent`) | `IsPMDStep.isPolicyInteriorDom`, `IsPMDStep.three_point_le`, `IsPMDStep.three_point_policy_le` | `RegularizedMDP.lean` |
| Algorithm 1 (`alg:exact-diagonal-td-pmd`) | `IsExactDiagTDPMD`, `exactDiagTDPMDSeq`, `isExactDiagTDPMD_exactDiagTDPMDSeq` | `ExactTDPMDBasic.lean` |
| Lemma 3.1 (`lem:diagonal-bellman-violation`) | `bellmanViolation_succ_le`, `bellmanViolation_le_pow_mul`, `critic_sub_violation_le_regPolicyQValue`, `critic_sub_violation_le_regOptQValue`, `critic_sub_violation_le_next_regPolicyQValue` | `ExactTDPMDBasic.lean` |
| Lemma 3.2 (`lem:diagonal-resolvent-comparison`) | `resolvent_transition_eq`, `resolvent_weight_comparison`, `resolventVisitation_stationary_eq`, `resolventEffectiveDiscount_stationary_eq` | `ExactTDPMDResolvent.lean` |
| Lemma 3.3 (`lem:diagonal-weighted-recursion`) | `diagPotential_succ_le` | `ExactTDPMD.lean` |
| Theorem 3.4 (`thm:diagonal-global-linear-convergence`) | `value_gap_le_diagIteratedConst`, `value_gap_le_diagIteratedConst_stationary`, `value_gap_le_diagIteratedConst_midpoint` | `ExactTDPMD.lean` |
| Corollary 3.5 (`cor:diagonal-pointwise-Q`) | `q_value_gap_le_diagIteratedConst` | `ExactTDPMD.lean` |
| Corollary 3.6 (`cor:diagonal-policy-convergence`) | `policy_l1_sq_le_diagIteratedConst` | `ExactTDPMD.lean` |
| Corollary 3.7 (`cor:unregularized-exact-td-pmd`) | `unregularized_constant_stepsize_avg_rate`, `unregularized_increasing_stepsize_rate` | `ExactTDPMD.lean` |
| Section 3 Example (2-state coordinate weighting) | `twoStateW_value_gap`, `twoStateI_value_gap`, `twoStateW_value_gap_lt_twoStateI_value_gap`, `twoState_joint_nonvacuity` | `TwoStateExample.lean` |
| Assumption 4.1 (`ass:off-policy-exploration`) | `IsErgodicBehavior`, `exists_behavior_exp_mixing` | `OffPolicyMarkov.lean` |
| Assumption 4.2 (`ass:markov-data-algorithm`) | `IsOffPolicyBatchParams` | `OffPolicyMarkov.lean` |
| Algorithm 2 (`alg:Expected-Regularized-TD-PMD`) | `stochPolicy`, `stochCritic` (`OffPolicyIterates.lean`), `offPolicyProdMeasure` (`OffPolicyMarkov.lean`) | `OffPolicyIterates.lean` |
| Corollary 4.1 (`cor:behavior-weighted-exact`) | `behavior_weighted_exact_value_gap` | `OffPolicyDecomposition.lean` |
| Lemma 4.2 (`lem:bounded-stochastic-critic-iterates`) | `stochCritic_abs_le` | `OffPolicyIterates.lean` |
| Lemma 4.3 (`lem:trajectory-regularity`) | `h_abs_sub_le_trajLipschitz`, `policy_l1_inf_sub_le`, `regPolicyQValue_sub_norm_le` | `OffPolicyBias.lean` |
| Lemma 4.4 (`lem:stochastic-error-bound`) | `ae_abs_condExp_stochAvgError_le`, `ae_norm_condExp_stochAvgError_le`, `abs_integral_stochAvgError_le` | `OffPolicyBias.lean` |
| Lemma B.1 (`lem:weighted-value-gap-reduction`) | `weighted_value_gap_reduction` | `OffPolicyDecomposition.lean` |
| Lemma B.2 (`lem:five-term-signed-critic-decomposition`) | `five_term_pathwise_decomposition`, `five_term_expectation_bound` | `OffPolicyDecomposition.lean` |
| Lemma B.3 (`lem:C-drift-bound`) | `sum_abs_termC_le` | `OffPolicyDecomposition.lean` |
| Lemma B.4 (`lem:D-drift-bound`) | `sum_abs_termD_le` | `OffPolicyDecomposition.lean` |
| Lemma B.5 (`lem:weighted-operator-drift`) | `abs_weighted_expected_termE_le` | `OffPolicyOperatorDrift.lean` |
| Lemma B.6 (`lem:F-noise-bound`) | `abs_integral_sum_termF_le` | `OffPolicyConvergence.lean` |
| Theorem 4.5 (`thm:off-policy-markov-value-gap`) | `offPolicy_expected_value_gap_le` | `OffPolicyConvergence.lean` |
| Corollary 4.6 (`cor:off-policy-markov-value-sample-complexity`) | `offPolicy_eps_value_gap_le`, `offPolicy_eps_sample_complexity_le`, `offPolicy_joint_nonvacuity` | `OffPolicyComplexity.lean` |
