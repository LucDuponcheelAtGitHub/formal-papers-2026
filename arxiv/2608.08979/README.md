# Formalization of `arXiv:2608.08979`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 2, Example 2.2(ii) (*Time-varying linear perturbation*, unlabelled, `main_preprint.tex` lines 710–725, `arXiv:2608.08979`)**:
   - **Note**: The example defines $\Phi_t(u) = \Phi(u) + a_t^\top u$ over the unconstrained domain $u \in \mathbb{R}^p$ and writes
     $$d_t = \sup_{u \in \mathbb{R}^p} |(a_{t+1} - a_t)^\top u| \le \sup_{u \in \mathbb{R}^p} \|u\| \|a_{t+1} - a_t\|,$$
     under the standing assumption that $d_t < \infty$ for all $t \ge 0$ (`main_preprint.tex` line 689). Whenever $a_{t+1} \neq a_t$, both suprema over all of $\mathbb{R}^p$ are $+\infty$, so $d_t < \infty$ fails unless either $a_{t+1} = a_t$ or the optimization variable $u$ is restricted to a bounded subset $\mathcal{U} \subset \mathbb{R}^p$ (cf. footnote 2 at `main_preprint.tex` line 689).
   - **Lean counterexample**: `Papers.arxiv_2608_08979.not_bddAbove_linear_perturbation` in `Papers/arxiv_2608_08979/ProblemFormulation.lean` proves on any real inner product space `E` that for any `Φ₀ : E → ℝ` and any `a : ℕ → E` with `a (t + 1) ≠ a t`, the range `{ |(Φ₀ u + ⟪a (t + 1), u⟫) - (Φ₀ u + ⟪a t, u⟫)| | u ∈ E }` is not bounded above (`¬ BddAbove ...`). In addition, `Papers.arxiv_2608_08979.linear_perturbation_counterexample_witness` proves for every `p ≥ 1` that `Φ_t(u) = ‖u‖^2 / 2 + ⟪a_t, u⟫` with `a_0 = 0`, `a_t = e_0` (`t ≥ 1`) satisfies all standing smoothness and lower-boundedness hypotheses (`HasLipschitzGrad 1` and `-1 / 2 ≤ Φ_t u` uniformly in `t, u`) while failing `BddAbove (Set.range fun u ↦ |Φ 1 u - Φ 0 u|)`.
   - **Formalized statement**: `Papers.arxiv_2608_08979.boundedDomainDrift_linear_perturbation_le` in `Papers/arxiv_2608_08979/ProblemFormulation.lean` restricts `u` to any closed ball `Metric.closedBall 0 R` (`0 ≤ R`) and proves the finite drift bound
     `sSup ((fun u ↦ |(Φ₀ u + ⟪a (t + 1), u⟫) - (Φ₀ u + ⟪a t, u⟫)|) '' Metric.closedBall 0 R) ≤ R * ‖a (t + 1) - a t‖`.

## Source & Attribution

- **Title**: *Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
- **Author(s)**: Gaspar Robert, Gianluca Bianchin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.08979 (`arXiv:2608.08979v2`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, algorithms, lemmas, theorems, corollaries, and propositions of Sections 2–5 and Appendix A of Gaspar Robert and Gianluca Bianchin, *Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback* (`arXiv:2608.08979`, compiled from `main_preprint.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external pillar axioms.

Scope boundaries and formalization notes:

- **Section 6 omitted**: All numerical simulation experiments and empirical plots in Section 6 (`sec:simulation_results`) are outside the formalization scope.
- **Measurability of `Ψ`**: The results for Algorithm 4.1 (`FeedbackOptimization.lean`, `ConstantDisturbance.lean`) assume joint continuity `Continuous (Function.uncurry Ψ)` alongside `TauCeti.HasLipschitzGrad` of the steady-state reduced cost and `L_{Ψ,y}`-Lipschitzness in `y`, ensuring measurability of the online oracle evaluations in Bochner integrals.
- **Algorithm 5.1 initial index**: Algorithm 5.1 (`alg:one_point_ds_residual`, `onePointResidualPair` in `Extensions.lean`) compares `Φ̃_{t+1}(u_t^+) ≤ Φ̃_t(u_{t-1}^+)` starting at `t = 0`, where `u_{-1}^+` is not otherwise specified in the pseudocode; `onePointResidualPair` parametrizes that initial reference point explicitly via `uPrev₀Plus` (which may be chosen as `u₀`).
- **Source note in Example 2.2(ii)**: The unboundedness of linear-perturbation drift over all of `ℝ^p` (`Example 2.2`, part (ii), unlabelled at `main_preprint.tex` lines 710–725) is disproved (including jointly with Assumption 2.1 in `linear_perturbation_counterexample_witness`) and repaired on bounded domains in `ProblemFormulation.lean` and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section / Results | Module | Key Declarations |
|:--- |:--- |:--- |
| Appendix A (Lemmas A.1–A.2: `lem:diminishing_stepsize_sums`, `lem:gaussian_one_sided`) | `Papers/arxiv_2608_08979/Appendix.lean` | `evenIndices`, `diminishingRatio`, `sum_diminishingRatio_ge`, `sum_diminishingRatio_sq_le`, `scaledGaussian`, `integral_norm_sq_scaledGaussian`, `integral_posPart_neg_inner_scaledGaussian`, `integral_norm_sq_indicator_inner_neg_scaledGaussian` |
| Section 2 (Assumption 2.1, `eq:objective_drift`, `as:inexact_oracle`, Examples 2.2–2.3) | `Papers/arxiv_2608_08979/ProblemFormulation.lean` | `oneStepDrift`, `cumDrift`, `oracleError`, `cumOracleError`, `oneStepDrift_exogenous_le`, `not_bddAbove_linear_perturbation`, `linear_perturbation_counterexample_witness`, `boundedDomainDrift_linear_perturbation_le`, `oneStepDrift_moving_minimizer_le`, `oracleError_smoothing_le`, `oracleError_adversarial_le` |
| Section 3.1 (Algorithm 2.1 `alg:two_point_ds_tv`, Theorem 3.1 `thm:two_point_tv_inexact` & specializations) | `Papers/arxiv_2608_08979/DirectSearchTV.lean` | `twoPointDSEven`, `twoPointDSIterate`, `canonicalSearchMeasure`, `two_point_tv_inexact_trajectory_bound`, `two_point_tv_inexact_trajectory_min`, `two_point_tv_inexact_bound`, `two_point_tv_inexact_min`, `two_point_tv_inexact_no_drift`, `two_point_tv_inexact_exact_oracle`, `two_point_tv_inexact_static_exact` |
| Sections 3.2–3.4 (Theorems 3.2 & 3.4 `thm:two_point_const`, `thm:two_point_diminishing`, Example 3.3, Remark 3.5 `rem:resolution_diminishing`, Example 3.6, Corollary 3.7 `cor:two_point_diminishing_asymptotic`, Proposition 3.8 `prop:instantaneous_local_regret`) | `Papers/arxiv_2608_08979/ComplexityAndRegret.lean` | `avgDriftAndOracleError`, `constProbingRatio`, `two_point_const_complexity`, `constant_resolution_lower_bound`, `two_point_diminishing_complexity`, `resolution_diminishing_verification`, `two_point_diminishing_asymptotic`, `instantaneousLocalRegretEven`, `instantaneousLocalRegretEven_const_le`, `instantaneousLocalRegretEven_const_choice_le`, `instantaneousLocalRegretEven_diminishing_le` |
| Sections 4.1–4.3 (Assumption 4.1 `as:plant_regular`, Algorithm 4.1 `alg:two_point_ds_fo`, Lemma 4.7 `lem:feedback_oracle_error`, Corollaries 4.10–4.11 `cor:two_point_fo`, `cor:two_point_fo_diminishing`) | `Papers/arxiv_2608_08979/FeedbackOptimization.lean` | `IsContractivePlant`, `steadyStateMap`, `steadyStateOutput`, `feedbackEvenPair`, `feedbackState`, `feedbackInput`, `feedbackOracle`, `feedbackInput_eq_twoPointDSIterate`, `feedback_drift_le`, `feedback_oracle_error_le`, `feedbackCumOracleError`, `two_point_fo_bound`, `two_point_fo_min`, `two_point_fo_diminishing_complexity`, `two_point_fo_min_of_integrable` |
| Section 4.4 (Assumption 4.12 `as:constant_disturbance`, Lemma 4.13 `lem:stepsize_dependent_bt`, Theorem 4.14 `thm:two_point_fo_diminishing_constant_d`) | `Papers/arxiv_2608_08979/ConstantDisturbance.lean` | `constDistRho`, `constDistC0`, `constDistCb`, `stepsize_dependent_oracle_error_decay_explicit`, `stepsize_dependent_oracle_error_decay`, `two_point_fo_diminishing_constant_d_complexity` |
| Section 5 (Algorithms 5.1–5.2 `alg:one_point_ds_residual`, `alg:three_point_ds_tv`) & 2D intended-domain witness | `Papers/arxiv_2608_08979/Extensions.lean` | `onePointResidualPair`, `onePointResidualIterate`, `threePointDSBlock`, `threePointDSIterate`, `linear2DPlant_isContractive`, `linear2DPlant_joint_nonvacuity`, `linear2DPlant_hypotheses_inhabited` |

Umbrella module: `Papers/arxiv_2608_08979.lean`.

## Verification

Every theorem is proved without `sorry` and relies solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`, verified by the Lean compiler, linter, module-system checker, and axiom auditor on `Papers.arxiv_2608_08979`.
