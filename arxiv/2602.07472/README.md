# Bandit Allocational Instability (`arXiv:2602.07472v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Bandit Allocational Instability* (`arXiv:2602.07472v1`), proved entirely
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or
unproved external theorems.

## Source & Attribution

- **Title**: *Bandit Allocational Instability*
- **Author(s)**: Yilun Chen, Jiaqi Lu
- **Copyright**: Copyright © 2026 Yilun Chen, Jiaqi Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.07472 (`arXiv:2602.07472v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are
  an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms (`UCB-f`), theorems, propositions, lemmas, corollaries, and
proof arguments from the compiled preprint (`Arxiv_main.tex`,
`arXiv:2602.07472v1`) are formalized under standard Lean axioms.

The empirical simulation `Example 1` and
illustrative Pareto frontier diagrams are numerical/illustrative figures rather than mathematical theorems
and are not formalized as numerical plots.

Two minor statement-level repairs identified during formalization (the missing divergence condition
`f(T) → ∞` in `\label{lem:n_i_asymptotics}` and the global monotonicity / `\rho = 2` boundary
assumptions in `\label{thm:ucb-f}`, and
`\label{cor:platform-value-lower-bound}`) are documented with compiling counterexamples and repaired
statements under `## Formalization Notes` below.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Preliminary.lean`](Papers/arxiv_2602_07472/Preliminary.lean) | Sec. 2, Sec. 6, App. A | `BanditInstance`, `SubgaussianClass`, `BoundedArmSubgaussianClass`, `BanditAlgorithm`, `BanditPolicy`, `allocVariability`, `IsRegularPolicy`, `IsActiveLearningPolicy`, `max_twoArmVariability_ge_local_step` |
| [`Impossibility.lean`](Papers/arxiv_2602_07472/Impossibility.lean) | Sec. 3, Sec. 6, App. A–B | `exists_const_liminf_policyWorstCaseRegret_mul_Variability_gt`, `exists_policyWorstCaseVariability_bounds_of_regret_le_sqrt_mul_log_rpow`, `tendsto_policyWorstCaseVariability_div_sqrt_atTop`, `exists_sSup_allocVariability_twoArmGaussianScaled_ge_of_regret_le_rpow`, `integral_twoArmGaussianTableMeasure_change_of_measure`, `exists_policy_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc` |
| [`FluidBalance.lean`](Papers/arxiv_2602_07472/FluidBalance.lean) | Sec. 4, App. C | `fluidPulls`, `IsAdmissibleExploration`, `powLogExploration`, `HasSubgaussianFluidGrowth`, `hasSubgaussianFluidGrowth_powLogExploration_half`, `no_pos_exploration_global_from_two`, `sqrt_div_powLogExploration_half_strictAnti`, `lemma_n_i_asymptotics_bounded_counterexample` |
| [`UCBConcentration.lean`](Papers/arxiv_2602_07472/UCBConcentration.lean) | Sec. 4, App. C | `ucbFAlgorithm`, `ucbFPolicy`, `isRegularPolicy_ucbFPolicy`, `ucbStoppedDiff`, `measureReal_ucbStoppedDiff_ge_le`, `exists_ucbF_pullCount_tail_bounds` |
| [`Achievability.lean`](Papers/arxiv_2602_07472/Achievability.lean) | Sec. 4, App. C–D | `ucbFPolicy_worstCaseRegret_isBigO`, `ucbFPolicy_worstCaseVariability_isBigO`, `ucbFPolicy_powLogExploration_bounds`, `isActiveLearningPolicy_ucbFPolicy_powLogExploration`, `ucbF_twoArm_worstCaseRegretVariability_le` |
| [`ParetoFrontier.lean`](Papers/arxiv_2602_07472/ParetoFrontier.lean) | Sec. 3–4, App. A, D | `exists_isBigO_sSup_allocVariability_twoArmGaussianScaled_of_policyWorstCaseRegret_isTheta`, `pareto_frontier_impossibility`, `pareto_frontier_achievability`, `regularUcbThenRoundRobinPolicy`, `pareto_region_achievability`, `liminf_policyWorstCaseRegretVariability_gt`, `liminf_ucbF_twoArm_regretVariability_lt` |
| [`Implications.lean`](Papers/arxiv_2602_07472/Implications.lean) | Sec. 5, App. E | `platformLoss`, `policyWorstCasePlatformLoss`, `platformLossScale`, `exists_const_liminf_policyWorstCasePlatformLoss_div_scale_gt`, `platformExplorationExp`, `ucbFPolicy_powLogExploration_platformLoss_bounds`, `ucbFPolicy_powLogExploration_platformLoss_isBigO` |
| [`SamplingStability.lean`](Papers/arxiv_2602_07472/SamplingStability.lean) | Sec. 5, App. E | `IsSamplingStable`, `IsSamplingStablePolicy`, `tendsto_armPullStdDev_div_atTop_of_samplingStable`, `not_isSamplingStablePolicy_of_minimax_regret`, `roundRobinPolicy`, `policyWorstCasePlatformLoss_roundRobinPolicy_le`, `isSamplingStablePolicy_roundRobinPolicy`, `isSamplingStablePolicy_ucbFPolicy_powLogExploration` |

## Formalization Notes

1. **Missing divergence condition `f(T) → ∞` in fluid pull-count asymptotics** (`Arxiv_main.tex:724–726`, Appendix C, `arXiv:2602.07472v1`):
   - The stated lemma assumes only that `f(t)` and `\sqrt{t} / f(t)` are increasing in `t` and concludes that `\inf_{\nu \in \mathfrak{P}_{\mathrm{sg}}} n_i^T` and `\inf_{\nu \in \mathfrak{P}_{\mathrm{sg}}} (n_2^T / f(T))` diverge as `T → ∞`. Without `f(T) → ∞`, this conclusion does not hold.
   - **Counterexample** (`Papers.arxiv_2602_07472.lemma_n_i_asymptotics_bounded_counterexample` in `FluidBalance.lean`): for any `M > 0`, `σ > 0`, the schedule `f(t) = 3/2 - 1 / (2 \sqrt{t})` is strictly positive and strictly increasing with `\sqrt{t} / f(t)` strictly increasing for all `t ≥ 1`, yet on `ν = twoArmGaussianScaled σ M ∈ SubgaussianClass M σ 2`, `fluidPulls ν f T 1 ≤ (3 / (2M))^2` and `secondBestFluidPulls ν f T / f T ≤ 3 / (2M^2)` for every `T ≥ 1`, so neither infimum diverges.
   - **Repair**: `Papers.arxiv_2602_07472.tendsto_sInf_fluidPulls_atTop`, `Papers.arxiv_2602_07472.tendsto_sInf_fluidPulls_div_f_atTop`, and `Papers.arxiv_2602_07472.tendsto_sInf_secondBestFluidPulls_div_f_atTop` include the divergence hypothesis `Tendsto f atTop atTop` (which holds automatically for every `IsAdmissibleExploration f` via `IsAdmissibleExploration.tendsto_atTop`), and all downstream results follow.

2. **Global exploration monotonicity from `t = 2` and the `\rho = 2` boundary schedule** (`Arxiv_main.tex:327–334` `\label{thm:ucb-f}`, `Arxiv_main.tex:415–419` `\label{cor:platform-value-lower-bound}`, `Arxiv_main.tex:733–746` `\label{lem:N_i_tail_bound}`, `arXiv:2602.07472v1`):
   - Requiring both `f(t) / \log t` and `\sqrt{t} / f(t)` to be non-decreasing globally for all `t ≥ 2` is unsatisfiable for any positive function `f` (`t₁ = 2, t₂ = 8` gives `3 f(2) ≤ f(8) ≤ 2 f(2)`), and the canonical schedules `f(t) = t^\gamma \log t` (`\gamma ∈ [0, 1/2)`) satisfy `\sqrt{t} / f(t)` non-decreasing only eventually (`t ≥ t₀`). Furthermore, at the upper endpoint `\rho = 2` of `\label{cor:platform-value-lower-bound}`, the prescribed schedule is `f(t) = \sqrt{t} \log t` (`powLogExploration (1 / 2)`), for which `\sqrt{t} / f(t) = 1 / \log t` is strictly decreasing on all `t ≥ 2`.
   - **Counterexamples** (`FluidBalance.lean`): `Papers.arxiv_2602_07472.no_pos_exploration_global_from_two` and `Papers.arxiv_2602_07472.sqrt_div_powLogExploration_half_strictAnti`.
   - **Repair**: `Papers.arxiv_2602_07472.IsAdmissibleExploration` requires eventual positivity and monotonicity of `f(t) / \log t` and `\sqrt{t} / f(t)` from some `t₀ ≥ 2` onward (covering all `powLogExploration γ` for `\gamma ∈ [0, 1/2)`), and `Papers.arxiv_2602_07472.HasSubgaussianFluidGrowth` captures the exact structural fluid-balance growth needed by the tail and moment proofs (satisfied directly by `powLogExploration (1 / 2)` via `Papers.arxiv_2602_07472.hasSubgaussianFluidGrowth_powLogExploration_half`), establishing `\label{lem:N_i_tail_bound}`, and `\label{cor:platform-value-lower-bound}` across the entire closed interval `\rho ∈ [0, 2]`.

## Technical Notes

- **Instance class & regularity**: In `Preliminary.lean`, `\mathfrak{P}_{\mathrm{sg}}(M, σ, \bar{K})`
  is modeled as `BoundedArmSubgaussianClass M σ Kbar` (requiring `2 ≤ K ≤ Kbar` so the class is
  nonempty). Standing regularity (`IsRegularAlgorithm`, `IsRegularPolicy`) captures symmetry under
  equal arm laws and `𝔼[N_{i, T}] ≥ 1` for `T ≥ K`. In `ParetoFrontier.lean`, the two-phase policy
  `regularUcbThenRoundRobinPolicy` aligns the deterministic round-robin Phase-2 length to a multiple
  of `K` (`regularPhase1Len`) so that it satisfies `IsRegularPolicy` alongside the interior Pareto
  rate guarantees of `\label{prop:pareto-region-achievability}`.
- **Variance scaling in two-armed lower bounds**: Statements phrased specifically in terms of the
  unit-variance two-armed Gaussian family `twoArmGaussian Δ` (e.g., `twoArmVariability` in
  `exists_policy_twoArmVariability_ge_of_minimax_regret_on_Icc` and
  `exists_isBigO_sSup_twoArmVariability_of_policyWorstCaseRegret_isTheta`) require `1 ≤ σ` so
  `twoArmGaussian Δ ∈ SubgaussianClass M σ 2`; general `0 < σ` counterparts are also proved on the
  scaled family `twoArmGaussianScaled σ Δ`
  (`exists_policy_allocVariability_twoArmGaussianScaled_ge_of_minimax_regret_on_Icc`,
  `exists_isBigO_sSup_allocVariability_twoArmGaussianScaled_of_policyWorstCaseRegret_isTheta`).
- **Appendix D proof refinements**: In the proof of `\label{prop:regret-variability}`
  (`ParetoFrontier.lean`), starting the recursive gap sequence at `\Delta_{0, T} = 0` would give
  `\Delta_{0, T} S_T(0) = 0` at `m = 0`; the formalized proof uses the shifted sequence `gapSeqPos`
  starting at `\sigma / (4 \sqrt{T})`, preserving `g_T(\tilde\Delta_{0, T}) ≥ 3T/8` and
  `\tilde\Delta_{m+1, T} ≤ 9 \tilde\Delta_{m, T}`. Similarly, the intermediate bound
  `E[(N_i - n_i)^2] ≤ 2 (K - 1)^2 (\log T)^2 n_2^2 / f(T)^2` keeps the `f(T)^2` denominator
  established in the `UCB-f` variance analysis.
- **Verification**:
  ```bash
  lake build
  lake exe runLinter --no-build
  lake exe module-system 'Papers.arxiv_2602_07472'
  ```
