# Threshold Structure of Optimal Policies in Restart POMDPs (`arXiv:2608.10936v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Threshold Structure of Optimal Policies in Restart POMDPs* by
Konstantin Avrachenkov, Alexey Piunovskiy, and Yi Zhang (`arXiv:2608.10936v1`).

## Module Map

- [`Papers/arxiv_2608_10936.lean`](Papers/arxiv_2608_10936/): Top-level umbrella re-exporting all
  paper modules.
- [`Papers/arxiv_2608_10936/Defs.lean`](Papers/arxiv_2608_10936/Defs.lean): Restart POMDP model, reduction to the Belief
  MDP on $\mathbf{S} = \mathbf{X} \times \mathbb{N}_0$, strategic probability measures,
  $\gamma$-discounted and long-run average cost criteria, threshold-structured policies,
  standing Assumptions 1–3, and joint non-vacuity witness.
- [`Papers/arxiv_2608_10936/Bellman.lean`](Papers/arxiv_2608_10936/Bellman.lean): One-step Ionescu–Tulcea trajectory
  conditioning, dynamic programming operator $T_\gamma$, monotone value iteration convergence,
  Bellman optimality equation $V_\gamma = T_\gamma V_\gamma$, measurable greedy Bellman selector,
  and cycle-cost identities for periodic restart policies.
- [`Papers/arxiv_2608_10936/DiscountedThreshold.lean`](Papers/arxiv_2608_10936/DiscountedThreshold.lean): Monotonicity of
  iterated expected state costs (`lem:PkF_increasing`), existence of $\gamma$-discounted optimal
  elapsed-time threshold policies (`thm:elapsed_time_threshold`), monotonicity of $k^\star_\gamma(x)$
  in $x$ under stochastic monotonicity (`thm:kstar_monotone_in_x`), and sufficiency of no-downward
  moves for one-step cost deterioration (`lem:ND_implies_PF_ge_F`).
- [`Papers/arxiv_2608_10936/UniformBound.lean`](Papers/arxiv_2608_10936/UniformBound.lean): Convergence $(P^k F)(x) \uparrow L$
  (`eq:PkF_le_L`), optimality of the always-$n$ policy when $k^\star_\gamma(x_0) = \infty$
  (`Kostia2026Lem01`), uniform boundedness of $k^\star_\gamma(x)$ as $\gamma \uparrow 1$
  (`thm:uni_bound_threshold`), and explicit uniform span/relative-value bound
  (`thm:bound_relative_value`).
- [`Papers/arxiv_2608_10936/AverageOptimality.lean`](Papers/arxiv_2608_10936/AverageOptimality.lean): Abelian inequality
  relating discounted and long-run average costs, vanishing-discount relative value limit, and
  existence of an average-optimal deterministic stationary threshold policy (`thm:average_opt`).

## Formalized Statements

All declarations live inside `namespace Papers.arxiv_2608_10936`:

| Paper Reference (`main.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| Section 2 (Restart POMDP) | `pomdpTransitionKernel`, `pomdpObsKernel`, `pomdpInitObsKernel`, `pomdpStepCost` | `Defs.lean` |
| Section 3 (Belief MDP reduction) | `BeliefState`, `beliefMeasure`, `beliefUpdate`, `beliefKernel`, `beliefStepCost` | `Defs.lean` |
| Section 3 (Policies & criteria) | `Policy`, `DetStationaryPolicy`, `strategicMeasure`, `discountedPolicyCost`, `optimalDiscountedValue`, `finiteHorizonPolicyCost`, `averagePolicyCost`, `optimalAverageCost` | `Defs.lean` |
| Definition 1 (`Kostia2026Def01`) | `thresholdPolicy`, `HasThresholdStructure` | `Defs.lean` |
| Assumption 1 (`ass:PFgeF`) | `OneStepCostDeterioration` | `Defs.lean` |
| Lemma 1 (`lem:PkF_increasing`) | `iterKernelCost_le_succ`, `iterKernelCost_mono`, `lintegral_iterKernelCost_mono` | `DiscountedThreshold.lean` |
| Theorem 1 (`thm:elapsed_time_threshold`) | `optimalThreshold`, `optimalThresholdDetPolicy`, `exists_discountedOptimal_thresholdPolicy` | `DiscountedThreshold.lean` |
| Theorem 2 (`thm:kstar_monotone_in_x`) | `IsStochasticallyMonotone`, `optimalThreshold_antitone` | `DiscountedThreshold.lean` |
| Lemma 2 (`lem:ND_implies_PF_ge_F`) | `HasNoDownwardMove`, `oneStepCostDeterioration_of_hasNoDownwardMove` | `DiscountedThreshold.lean` |
| Assumption 2 (`ass:UniGeo`) | `HasGeometricErgodicCost` | `Defs.lean` |
| Equation (`eq:PkF_le_L`) | `iterKernelCost_toReal_le_L_of_deterioration`, `tendsto_iterKernelCost_toReal` | `UniformBound.lean` |
| Lemma 3 (`Kostia2026Lem01`) | `alwaysNoIntervention_optimal_of_optimalThreshold_eq_top` | `UniformBound.lean` |
| Assumption 3 (`ass:TG`) | `TransientGainDominates` | `Defs.lean` |
| Theorem 3 (`thm:uni_bound_threshold`) | `exists_uniform_bound_optimalThreshold` | `UniformBound.lean` |
| Theorem 4 (`thm:bound_relative_value`) | `relativeValue_uniform_bound` | `UniformBound.lean` |
| Theorem 5 (`thm:average_opt`) | `abelian_discounted_le_average`, `limitRelValue`, `exists_averageOptimal_thresholdPolicy` | `AverageOptimality.lean` |

## Scope & Verification

Every definition, standing assumption, lemma, and theorem in the active body of
`main.tex` (`arXiv:2608.10936v1`) is formalized on general Borel
state spaces `X` without finiteness or countability restrictions, and all proofs are checked
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Threshold Structure of Optimal Policies in Restart POMDPs*
- **Authors**: Konstantin Avrachenkov, Alexey Piunovskiy, Yi Zhang
- **Copyright**: Copyright © 2026 Konstantin Avrachenkov, Alexey Piunovskiy, and Yi Zhang.
- **Source**: [https://arxiv.org/abs/2608.10936](https://arxiv.org/abs/2608.10936) (`arXiv:2608.10936v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided "as is" without warranties of any kind (CC BY 4.0, Section 5).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and
  accompanying documentation adapted from the original preprint.
- **Non-Endorsement**: The original authors have not reviewed or endorsed this adaptation
  (CC BY 4.0, Section 2(a)(5)(B)).
