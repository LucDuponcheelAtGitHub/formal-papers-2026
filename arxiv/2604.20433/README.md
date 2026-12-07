# Formalization of *On Reward-Balancing Methods for Reinforcement Learning* (`arXiv:2604.20433v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record formalization notes and statement discrepancies identified while verifying Simone Baroncini, Bahman Gharesifard, and Giuseppe Notarstefano, *"On Reward-Balancing Methods for Reinforcement Learning"*, `arXiv:2604.20433v1`, against `main_on_rb_methods.tex`.

### 1. Closedness of the Full Quotient Map in `th:normal_set_characterization`

- **Source location**: Section 4.1 (`subsec:section_1A`), proof of Theorem `th:normal_set_characterization` (`main_on_rb_methods.tex`, lines 745–750).
- **Note**: After establishing that $q^{-1}(q(U))$ is closed in $\mathrm{Map}(\mathcal{U}, \mathbb{R})$ for every closed subset $U \subseteq \mathcal{N}$, the proof writes that *"This further implies that $q$ is also a closed map"*. While $q|_{\mathcal{N}}$ is indeed a closed map and a homeomorphism (so the theorem statement itself holds as claimed), the unrestricted quotient map $q : \mathrm{Map}(\mathcal{U}, \mathbb{R}) \to \mathrm{Map}(\mathcal{U}, \mathbb{R}) / {\sim_\ell}$ is not a closed map in general.
- **Counterexample (`Papers.arxiv_2604_20433.not_isClosedMap_affineQuotient`)**: In `Papers/arxiv_2604_20433/NormalMDP.lean`, consider a 1-state, 2-action MDP (`Fin 2 → Fin 1`, `γ = 0`, deterministic transition) and the closed hyperbola branch $C = \{r \in \mathbb{R}^2 : r_0 \ge 0,\ (r_1 - r_0) r_0 = 1\}$. Its saturation $q^{-1}(q(C)) = \{r \in \mathbb{R}^2 : r_1 - r_0 > 0\}$ is open and not closed (contains $(0, \varepsilon / 2)$ for all $\varepsilon > 0$ but omits $0$), so $q(C)$ is not closed.
- **Formalized resolution**: `isClosedMap_normalSet_quotient` proves directly that the restricted map $q|_{\mathcal{N}} : \mathcal{N} \to \mathrm{Map}(\mathcal{U}, \mathbb{R}) / {\sim_\ell}$ is closed (since $q^{-1}(q(K)) = \mathcal{P}^{-1}(K)$ for $K \subseteq \mathcal{N}$ and $\mathcal{P}$ is continuous), which directly proves the quotient homeomorphism `normalSetQuotientHomeomorph` without requiring $q$ itself to be a closed map.

### 2. Leading Factor `2` in `lem:martingale_properties`

- **Source location**: Section 6.2 (`subsec:section_3B`), Lemma `lem:martingale_properties` (`main_on_rb_methods.tex`, lines 1497–1553, Equation (1507)).
- **Note**: Equation (1507) states
  $$\mathbb{P}\!\left(\sup_{t \in \mathbb{N}} \|M_t\|_\infty \ge \varepsilon\right) \le 2 \exp\!\left(-\frac{\varepsilon^2}{2 \mu^2 \gamma^2 \sum_{\tau=0}^\infty \|\Delta_\tau\|_\infty^2}\right)$$
  by invoking Pinelis (1994, Theorem 3.5) for $(\mathbb{R}^m, \|\cdot\|_2)$ while substituting the $\ell_\infty$ increment bound $\|M_t - M_{t-1}\|_\infty \le \mu \gamma \|\Delta_{t-1}\|_\infty$ into the quadratic variation bound instead of the Euclidean increment bound $\|M_t - M_{t-1}\|_2 \le \sqrt{m} \|M_t - M_{t-1}\|_\infty$. For $|U| = m \ge 2$, the leading factor `2` does not hold in general.
- **Counterexample (`Papers.arxiv_2604_20433.not_martingale_max_bound_factor_two`)**: In `Papers/arxiv_2604_20433/StochasticDeviation.lean`, taking $X = \mathrm{Fin}\ 2$, $U = \mathrm{Fin}\ 2$, $s = \mathrm{id}$, $f(u) = \frac{1}{2} \delta_0 + \frac{1}{2} \delta_1$, $\gamma = 1/2$, $\mu = 1$, $\varepsilon = 1$, $\Delta_0 = \Delta_1 = (1, -1)$ (and $\Delta_t = 0$ for $t \ge 2$), and i.i.d. fair-coin row realizations $\hat{F}_t(u) \in \{\delta_0, \delta_1\}$ yields exact martingale probability
  $$\mathbb{P}\!\left(\exists t \in \mathbb{N},\ \|M_t\|_\infty \ge 1\right) \ge \mathbb{P}\!\left(\|M_2\|_\infty \ge 1\right) = \frac{3}{4} > 2 e^{-1}.$$
- **Formalized resolution**: `prob_sup_norm_deviationMartingale_ge_le` (along with the finite-horizon bound `prob_exists_le_norm_deviationMartingale_ge_le`) establishes the corrected tail bound with leading factor `2 * Fintype.card U` via coordinate-wise maximal Azuma–Hoeffding (`PaperLib.Probability.Martingale.MaximalAzuma`) and a union bound. Moreover, Theorem `th:probability_bound_deviation` (Equation (1614)) still holds with leading factor `2` (`probability_bound_deviation`) because both $h(\hat{R}_\tau)$ and $h(R_\tau)$ remain nonpositive and agree at $\tau = 0$, making the sharp supremum deviation strictly smaller than `baseThreshold` whenever `hmax proj r₀ ≠ 0`; the martingale-derived bound with repaired factor `2 * Fintype.card U` is also provided as `probability_bound_deviation_via_martingale`.

## Source & Attribution

- **Title**: *On Reward-Balancing Methods for Reinforcement Learning*
- **Author(s)**: Simone Baroncini, Bahman Gharesifard, Giuseppe Notarstefano
- **Copyright**: Copyright © 2026 Simone Baroncini, Bahman Gharesifard, Giuseppe Notarstefano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.20433 (`arXiv:2604.20433v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2604_20433` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers every compiled mathematical definition, construction, lemma, proposition, theorem, corollary, and concrete MDP example in Sections 3–6 of `main_on_rb_methods.tex` (`arXiv:2604.20433v1`), with two verified source discrepancies documented and resolved in `## Formalization Notes` (`not_isClosedMap_affineQuotient` and `not_martingale_max_bound_factor_two`). Empirical Monte Carlo simulation plots (Figures 7–9 in Section 6.3) lie outside formal theorem-proving scope, while the scenario MPC optimization problem (`eq:scenario_optimal_control_problem`) and the unique optimal policy calculation for the Section 6.3 2-state 5-action MDP (`exampleMDP_unique_optPolicy`) are formalized in full.

## Module Map

| Module | Mathematical Scope |
|:--- |:--- |
| [Papers/arxiv_2604_20433.lean](Papers/arxiv_2604_20433/) | Top-level re-export umbrella for the paper formalization. |
| [Defs.lean](Papers/arxiv_2604_20433/Defs.lean) | MDP fiber bundle (`ActionFiber`, `Policy`), Bellman operators (`policyBellmanOp`, `optBellmanOp`), value/advantage/Q functions, `hmax`, comparable/reward-coupled/model-coupled MDPs, and matrix representations. |
| [NormalMDP.lean](Papers/arxiv_2604_20433/NormalMDP.lean) | Normal MDPs (`IsNormalMDP`), advantage-preserving transformations (`rewardTransform`), affine equivalence (`AffineEquiv`), normal set (`normalSet`, `normalSetSection`), `rewardSpaceHomeomorph`, `normalSetQuotientHomeomorph`, `not_isClosedMap_affineQuotient`, and `TauCeti.PrincipalBundle` structure (`normalPrincipalBundle`). |
| [SymmetryAndAdmissible.lean](Papers/arxiv_2604_20433/SymmetryAndAdmissible.lean) | Group-invariant MDPs (`IsGroupInvariantMDP`, `lem:reward_transform_group_invariant_mdp`, `prop:g_invariance`), 3-state cyclic corridor reduction, nonpositivity shift (`wlog_reward_nonpositivity`), action half-spaces/hyperplanes, and admissible set properties (`admissibleSet_nonempty_compact_convex`, `nonposTransformSet_subset_overestimateSet`, `admissibleSet_eq_nonpos_and_transform_nonpos`). |
| [ControlLaws.lean](Papers/arxiv_2604_20433/ControlLaws.lean) | Reward orbit dynamics, normalizing-control characterization (`isNormalizingControl_iff_tendsto_sum`), ideal output feedback, full-output feedback (`fullOutputControl`), safe reward-balancing (`safeRBFeedback`, `safeRBFeedback_eq_sInf_component`), and finite-horizon OCP unique optimality (`idealFeedbackControl_finiteOCP_unique_optimal`). |
| [ApproximateModel.lean](Papers/arxiv_2604_20433/ApproximateModel.lean) | Approximate-model policy-value perturbation (`policyValue_rewardTransform_perturbed`), `ℓ²` deviation bound (`norm_policyValue_rewardTransform_perturbed_sub_le`), largest model-invariant admissible set (`modelInvariantSet_eq_iInter_admissibleSet`), robust normalization (`sufficient_condition_for_robust_normalization`, `full_feedback_is_robust`), and geometric input decay (`geometric_input_convergence`). |
| [InfiniteHorizonOCP.lean](Papers/arxiv_2604_20433/InfiniteHorizonOCP.lean) | Infinite-horizon OCP feasibility and unique ideal optimality (`idealFeedbackControl_infiniteOCP_unique_optimal`), uniform contraction factor via finitely generated polyhedral cones (`PointedCone.DualFG.fg`), Tychonoff compactness of trajectory space (`isCompact_infiniteOCPSeqSet`), and existence of finite-cost optimal solutions (`sufficient_conditions_infiniteOCP_feasible_and_optimal`). |
| [StochasticDeviation.lean](Papers/arxiv_2604_20433/StochasticDeviation.lean) | Matrix `ℓ_∞` bounds, deviation martingale (`martingale_deviationMartingale`), repaired maximal tail inequality (`prob_sup_norm_deviationMartingale_ge_le`), `n=2, m=2` counterexample (`not_martingale_max_bound_factor_two`), closed-loop deviation bounds (`probability_bound_deviation`, `probability_bound_deviation_via_martingale`, `probability_bound_deviation_tight_hmax`), scenario MPC (`exists_optimal_scenarioMPC`), and Section 6.3 2-state 5-action MDP (`exampleMDP_unique_optPolicy`). |
