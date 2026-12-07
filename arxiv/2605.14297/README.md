# Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients (`arXiv:2605.14297v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients*
- **Author(s)**: Matias Alvo, Daniel Russo, Yash Kanoria
- **Copyright**: Copyright © 2026 Matias Alvo, Daniel Russo, Yash Kanoria (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14297 (`arXiv:2605.14297v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Formalization Scope

This repository formalizes the mathematical definitions, constructions, examples, propositions, theorems, and corollaries of `arXiv:2605.14297v1` in Lean 4 strictly inside `namespace Papers.arxiv_2605_14297`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- All theoretical results are formalized in full generality over Euclidean state/action spaces and separable real Hilbert parameter spaces:
  - Exogenous disturbance-form MDPs, hybrid discrete-continuous action MDPs, piecewise-smooth MDPs (PS-MDPs), and bidirectional policy/rollout equivalence (`Prop. 1`, Section 2.1 & Appendix A).
  - Joint Replenishment Problem (JRP), Switched LQR, and 2-period lead-time inventory control examples (Sections 2.1, Appendix A.2--A.4).
  - Mixed Policy Gradient Theorem (`Thm. 1`, `eq:grad-phi`, `eq:grad-kappa`, Section 2.2 & Appendix B.1--B.3), including baseline/value-function variance-reduction identities and the purely continuous (`Unique X`) special case.
  - Stop-grad surrogate loss (`alg:hpo-loss`, `HPOFull` and `HPONoCross`, Section 2.2).
  - Vanishing cross-term theorem for near-best discrete responses (`Thm. 2`, Section 3.3 & Appendix C), together with the multi-mode bandit witness.
  - Score-function policy gradient theorem for fully stochastic hybrid policies (`eq:sf-gradient`, Appendix B.4), together with a logistic-softmax + Cauchy non-vacuity witness.
  - Batch-level gradient alignment, split-sample `Signal` and `RMSE` (including equality with $\mathrm{Tr}(\Sigma)$), SNR, leave-one-out `CrossAlign`, and self-inclusion bias (Appendix D.3).
- Experimental sections reporting empirical benchmark plots, simulation tables, and neural-network hyperparameter configurations (Sections 3.1--3.2, 4, and Appendix D.1--D.2) contain no mathematical theorems and lie outside the formal theorem scope.
- Two statement clarifications identified in `arXiv:2605.14297v1`—concerning state-variable regularity in `prop:ps-mdp-factorization` and literal pointwise/almost-everywhere differentiability in `ass:policy-regularity` / `thm:mixed-gradient`—are documented with machine-checked counterexamples and sharp repaired hypotheses under [`## Formalization Notes`](#formalization-notes) below.

---

## Formalization Notes

### 1. Piecewise-Smooth MDP Factorization (`prop:ps-mdp-factorization`, `neurips_2026.tex:673`, `arXiv:2605.14297v1`)

- **Source statement**: In Appendix A.1 (`neurips_2026.tex`, lines 679--727), Definition `def:ps-mdp` requires that for each action-partition region $j \in [J]$, the restricted cost $c|_{\mathcal{B}^j}(s, a, \xi)$ and transition $f|_{\mathcal{B}^j}(s, a, \xi)$ be continuous and almost everywhere differentiable with respect to the action $a \in \mathcal{B}^j$, for each fixed $(s, \xi)$. Proposition `prop:ps-mdp-factorization` then asserts that the augmented hybrid MDP $\tilde{\mathcal{M}}$ satisfies Assumption 2 (`assumption:smoothness-for-continuous`, lines 660--669), which requires $c(s, (x, b), \xi)$ and $f(s, (x, b), \xi)$ to be continuous and almost everywhere differentiable **jointly** in $(s, b) \in \mathcal{S} \times \mathcal{B}^x$. Action-wise regularity in $a$ alone imposes no continuity or differentiability condition in the state variable $s$, so the conclusion does not follow under the stated definition.
- **Formal counterexample (`Papers/arxiv-2605.14297/PiecewiseSmooth.lean`)**:
  - `counterexamplePSMDP` constructs a 1-dimensional `ExogenousMDP` with $d_{\mathcal{S}} = 1$, $p = 1$, $J = 1$, $\mathcal{S} = \mathcal{A} = \mathcal{B}^0 = \mathbb{R}$, $f \equiv 0$, and $c(s, a, \xi) = \mathbf{1}\{s_0 > 0\}$.
  - `isPSMDP_counterexamplePSMDP` proves that `counterexamplePSMDP` satisfies all conditions of `IsPSMDP` (`def:ps-mdp`).
  - `not_hasSmoothContinuousDynamics_ofPSMDP_counterexample` proves that `HybridMDP.ofPSMDP isPSMDP_counterexamplePSMDP (Measure.dirac ())` fails `HybridMDP.HasSmoothContinuousDynamics` (`assumption:smoothness-for-continuous`), because $s \mapsto c(s, 0, ())$ is discontinuous at $s_0 = 0$.
- **Repaired statement (`Defs.lean`, `PiecewiseSmooth.lean`)**: `HasJointRegionRegularity` replaces action-wise regularity on $\mathcal{B}^j$ with joint continuity and Lebesgue almost-everywhere differentiability on $\mathcal{S} \times \mathcal{B}^j$ for every $j \in [J]$ and disturbance $\xi$. Under `IsPSMDP` and `HasJointRegionRegularity`, `psmdp_hybrid_equivalence` proves `HasSmoothContinuousDynamics` together with the exact bidirectional policy, trajectory, cost, and finite-horizon objective equivalence.

### 2. Policy Regularity and Pointwise Differentiability in Theorem 1 (`ass:policy-regularity` and `thm:mixed-gradient`, `neurips_2026.tex:387`, `neurips_2026.tex:978`, `arXiv:2605.14297v1`)

- **Source statement**: In `neurips_2026.tex`, Assumption 3 (`ass:policy-regularity`, lines 978--995) requires pointwise continuity and only almost-everywhere differentiability of the policy mappings (together with almost-everywhere existence and uniform boundedness of the gradients $\nabla_\phi \log \pi^{\mathcal{X}}_\phi(x_t \mid s_t(\kappa))$, $\nabla_\kappa \log \pi^{\mathcal{X}}_\phi(x_t \mid s_t(\kappa))$, and $\nabla_\kappa c(s_t(\kappa), (x_t, b_\kappa(s_t(\kappa), x_t)), \xi_t)$), and Theorem 1 (`thm:mixed-gradient`, lines 387--410) states differentiability of $J(\theta)$ and the gradient formula $\nabla_\theta J(\theta) = (\nabla_\phi J(\theta), \nabla_\kappa^{\mathrm{cross}} J(\theta) + \nabla_\kappa^{\mathrm{PW}} J(\theta))$ under those conditions. Because Lebesgue almost-everywhere conditions in parameter space permit non-differentiable kinks at a fixed evaluation parameter $\theta_0$—and deterministic continuous trajectories can land on cost/transition kinks with positive disturbance probability—literal Assumption 3 together with `HasSmoothContinuousDynamics` does not imply differentiability of $J$ at a given $\theta_0$.
- **Formal counterexample (`Papers/arxiv-2605.14297/PolicyRegularityErrata.lean`)**:
  - `errataRampMDP` is a 1-dimensional `HybridMDP` ($d_{\mathcal{S}} = 1$, $p = 1$, $X = \mathrm{Unit}$, $\Xi = \mathrm{Unit}$) with $f \equiv 0$, $c(s, ((), b), ()) = \min(\max(b_0, 0), 1)$, and discount $\gamma = 1/2$, paired with the linear policy `errataRampPolicy` ($b_\kappa(s, ()) = \kappa e_0$).
  - `hasSmoothContinuousDynamics_errataRampMDP` and `hasLiteralPolicyRegularity_errataRamp` verify both `HybridMDP.HasSmoothContinuousDynamics` (`assumption:smoothness-for-continuous`) and `HasLiteralPolicyRegularity` (`ass:policy-regularity`) at $\theta_0 = (0, 0)$.
  - `not_differentiableAt_objectiveJ_of_literalAssumptions` proves that $J(0, \kappa) = 2 \min(\max(\kappa, 0), 1)$ is not differentiable wrt $\kappa$ at $\kappa = 0$ and $J$ is not jointly differentiable at $\theta_0 = (0, 0)$.
- **Repaired statement (`MixedGradient.lean`, `PolicyRegularityErrata.lean`, `MixedGradientMain.lean`)**: `HasMixedGradientRegularity` strengthens Assumption 3 to local neighborhood differentiability on open preconnected parameter neighborhoods $U_\Phi \ni \phi_0$ and $U_K \ni \kappa_0$: $\phi \mapsto \pi^{\mathcal{X}}_\phi(x \mid s)$ is positive and differentiable on $U_\Phi$ with uniformly bounded log-score derivative, and for every finite prefix $(t, x_{0:t})$, for $\mu_\xi^{\otimes (t+1)}$-almost every $\xi_{0:t}$, $(\phi, \kappa) \mapsto \pi^{\mathcal{X}}_\phi(x_u \mid s_u(\kappa))$ and $\kappa \mapsto c(s_t(\kappa), (x_t, b_\kappa(s_t(\kappa), x_t)), \xi_t)$ are differentiable everywhere on $U_\Phi \times U_K$ with uniform derivative bounds (with a global differentiable sufficient condition `HasMixedGradientRegularity.of_differentiable` in `PolicyRegularityErrata.lean`). Under `HasMixedGradientRegularity`, `hasFDerivAt_objectiveJ`, `hasGradientAt_objectiveJ`, `hasGradientAt_objectiveJ_phi`, and `hasGradientAt_objectiveJ_kappa` in `MixedGradientMain.lean` establish Theorem 1 without exception. Analogous local parameter-neighborhood regularity `HasStochasticSFRegularity` is defined in `StochasticPolicyGradient.lean` and used to prove the Appendix B.4 score-function policy gradient theorem (`eq:sf-gradient`) in `StochasticPolicyGradientMain.lean`.

---

## Module Map

| Module | Contents | Paper Location |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2605_14297/Defs.lean) | `ExogenousMDP`, `HybridMDP`, `HybridMDP.HasSmoothContinuousDynamics`, `IsPSMDP`, `HasJointRegionRegularity`, `DiscretePolicy`, `ContPolicy`, `ParamHybridPolicy`, deterministic realized trajectories | Sec. 2.1, Sec. 2.2, App. A.1 |
| [`TrajectoryKernel.lean`](Papers/arxiv_2605_14297/TrajectoryKernel.lean) | Single-step kernel `stepActionNoiseKernel`, Ionescu-Tulcea kernels `hybridTrajKernel`, measures `hybridTrajMeasure` and `hybridJointMeasure`, Lebesgue finite-prefix law | Sec. 2.2, App. B.1 |
| [`Trajectory.lean`](Papers/arxiv_2605_14297/Trajectory.lean) | Bochner finite-prefix expectation expansion and time-homogeneous Markov prefix-tail conditioning | App. B.3, App. C |
| [`ValueFunctions.lean`](Papers/arxiv_2605_14297/ValueFunctions.lean) | `stageExpectedCost`, `valueFn`, `objectiveJ`, `actionValueFn`, `postDiscreteQ`, `postDiscreteAdv`, epoch conditioning, and zero-mean score orthogonality | Sec. 2.2, Sec. 3.3, App. B.1--B.3 |
| [`Bellman.lean`](Papers/arxiv_2605_14297/Bellman.lean) | Banach-valued Markov tower identity, Bellman equation, continuation Q-difference identity, and Performance Difference Lemma | App. B.3, App. C |
| [`PiecewiseSmooth.lean`](Papers/arxiv_2605_14297/PiecewiseSmooth.lean) | Bidirectional PS-MDP / Hybrid-MDP equivalence (`psmdp_hybrid_equivalence`), ERRATA Item 1 counterexample (`counterexamplePSMDP`), and 2-period inventory control (`example:inv-control`) | App. A.1--A.2 |
| [`Examples.lean`](Papers/arxiv_2605_14297/Examples.lean) | Multi-item Joint Replenishment Problem (original, exact PS-MDP, and $\epsilon$-hypercube models) and Switched LQR (`ex:jrp`, `ex:slqr`) | Sec. 2.1, App. A.3--A.4 |
| [`MixedGradient.lean`](Papers/arxiv_2605_14297/MixedGradient.lean) | Score functions, repaired local neighborhood regularity `HasMixedGradientRegularity`, and stagewise differentiation (`hasFDerivAt_stageExpectedCost`) | Sec. 2.2, App. B.2--B.3 |
| [`PolicyRegularityErrata.lean`](Papers/arxiv_2605_14297/PolicyRegularityErrata.lean) | ERRATA Item 2 literal-regularity counterexample (`errataRampMDP`), global differentiable constructor `HasMixedGradientRegularity.of_differentiable`, and joint witness `hasMixedGradientRegularity_witness` | Sec. 2.2, App. B.2 |
| [`MixedGradientMain.lean`](Papers/arxiv_2605_14297/MixedGradientMain.lean) | Full Mixed Policy Gradient Theorem (`hasFDerivAt_objectiveJ`, `hasGradientAt_objectiveJ`, `hasGradientAt_objectiveJ_phi`, `hasGradientAt_objectiveJ_kappa`), baseline/$Q - V$ subtraction, and `hasGradientAt_objectiveJ_witness` | Sec. 2.2, App. B.3, App. D.3 |
| [`SurrogateLoss.lean`](Papers/arxiv_2605_14297/SurrogateLoss.lean) | Purely continuous (`Unique X`) pathwise case and `HPO_loss` (`HPOFull` vs `HPONoCross`) exact gradient recovery at anchor | Sec. 2.2, `alg:hpo-loss` |
| [`CrossTerm.lean`](Papers/arxiv_2605_14297/CrossTerm.lean) | `IsEpsBestResponse`, `expectedCrossTerm`, `CrossTermRegularity`, Theorem 2 (`norm_expectedCrossTerm_le`), best-response corollary, and multi-mode witness | Sec. 3.3, App. B.3.1, App. C |
| [`StochasticGradient.lean`](Papers/arxiv_2605_14297/StochasticGradient.lean) | `StochasticContPolicy`, `ParamStochasticHybridPolicy`, Ionescu-Tulcea trajectory measure `sfTrajMeasure`, finite-prefix density, and Markov tower identity | App. B.4 |
| [`StochasticPolicyGradient.lean`](Papers/arxiv_2605_14297/StochasticPolicyGradient.lean) | Stochastic log-scores (`sfJointLogScore_eq`), `sfPolicyGrad`, `HasStochasticSFRegularity`, and single-step null-set / differentiable constructors | App. B.4 (`eq:sf-gradient`) |
| [`StochasticPolicyGradientStage.lean`](Papers/arxiv_2605_14297/StochasticPolicyGradientStage.lean) | Stagewise differentiability (`hasFDerivAt_sfStageExpectedCost`), gradient bounds, and infinite-horizon summation-tower interchange | App. B.4 (`eq:sf-gradient`) |
| [`StochasticPolicyGradientMain.lean`](Papers/arxiv_2605_14297/StochasticPolicyGradientMain.lean) | Score-Function Policy Gradient Theorem (`hasFDerivAt_sfObjectiveJ`, `hasGradientAt_sfObjectiveJ*`) and logistic-softmax + Cauchy non-vacuity witness | App. B.4 (`eq:sf-gradient`) |
| [`GradientAlignment.lean`](Papers/arxiv_2605_14297/GradientAlignment.lean) | Batch estimators, $1/B$ variance scaling, split-sample `Signal` and `RMSE` ($\mathrm{Tr}(\Sigma)$), SNR, leave-one-out `CrossAlign`, and self-inclusion bias | Sec. 4.2, App. D.3 |
