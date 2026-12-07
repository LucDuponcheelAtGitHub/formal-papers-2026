# On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 (`v4.36.0`) formalization of all definitions, algorithms,
supporting lemmas, and main theorems of `arXiv:2605.07459` (v1), verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty Sets*
- **Author(s)**: Ali Asadi, Krishnendu Chatterjee, Alipasha Montaseri, Ali Shafiee
- **Copyright**: Copyright © 2026 Ali Asadi, Krishnendu Chatterjee, Alipasha Montaseri, Ali Shafiee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07459 (`arXiv:2605.07459v1`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies infinite-horizon $\gamma$-discounted $(s, a)$-rectangular Robust Markov Decision
Processes (RMDPs) and Robust Markov Chains (RMCs) with transition uncertainty sets given by $L_p$
balls ($p \in \mathbb{N}_{\ge 1} \cup \{\infty\}$) around nominal distributions on explicit
successor sets, establishing a sharp dichotomy for constant discount factors $\gamma \in (0, 1)$:

1. **General Compact-Uncertainty Reduction from RMDPs to RMCs (Theorem 1)**: Policy Iteration
   (`RMDP-PI`, Algorithm 1) terminates in $O(n m \log(1 - \gamma) / \log \gamma)$ iterations for any
   compact nonempty uncertainty sets, requiring two RMC oracle evaluations per iteration (via an
   augmented $(n m + n)$-state batch RMC for simultaneous policy improvement across all states).
2. **Strongly Polynomial Time for $L_1$ and $L_\infty$ RMCs (Theorem 2)**: Policy Iteration
   (`RMC-PI`, Algorithm 2) coupled with greedy worst-case transition solvers (`Lone-Max`,
   Algorithm 3, and `Linf-Max`, Algorithm 4) terminates in
   $O(n^3 \log n \log((1 - \gamma) / n) / \log \gamma)$ iterations via potential-function halving
   and Siegel-type dyadic pigeonhole bounds on bounded-coefficient subset sums.
3. **$p$-ROOT-SUM-Hardness and $\exists\mathbb{R}$ Membership for $1 < p < \infty$ (Theorem 3)**:
   For every fixed integer $p > 1$ and rational discount factor $\gamma \in (0, 1)$, deciding
   whether the optimal value of a rational $L_p$-ball RMC exceeds a rational threshold is both
   $p$-ROOT-SUM-hard (via polynomial-time equivalence of $p$-ROOT-SUM and $(p / (p - 1))$-ROOT-SUM
   and Hölder duality on a greedy $p$-th power gadget RMC) and in $\exists\mathbb{R}$ (via a
   polynomial-time multi-tape Turing machine reduction to existential real arithmetic using
   Bellman equations and KKT conditions under Slater's condition).

## Main Results & Source Mapping

| Source Item | Lean 4 Declaration(s) (`namespace Papers.arxiv_2605_07459`) | Module |
| :--- | :--- | :--- |
| Section 2: MCs, RMCs, $(s, a)$-rectangular RMDPs, $L_1 / L_\infty / L_p$ balls, `RMDP-PI` (Algorithm 1) & `RMC-PI` (Algorithm 2) | `MarkovChain`, `RMC`, `RMDP`, `l1BallSet`, `linfBallSet`, `lpBallSet`, `RMDP.IsPolicyIterationRun`, `RMC.IsPolicyIterationRun` | `Defs.lean` |
| Appendix A: Contraction, potential bounds, action elimination, iteration bound, and batch RMC (Lemmas 1–8) | `lemma_contractive_value_iteration_rmdp`, `lemma_optimal_value_lower_bound_rmdp`, `lemma_consecutive_policy_iteration_bound_rmdp`, `lemma_lowerbound_potential_rmdp`, `lemma_upperbound_potential_rmdp`, `lemma_lower_upper_combination_rmdp`, `lemma_action_elimination`, `thm_rmdp_iterations`, `RMDP.batchRMC`, `lemma_line10_computation` | `Theorem1.lean` |
| **Theorem 1** (Strongly polynomial RMDP-PI with RMC oracle) | `theorem_oracle_access`, `witness_theorem1_nonvacuous` | `Theorem1.lean` |
| Appendix B.1.1: `Lone-Max` (Algorithm 3), `Linf-Max` (Algorithm 4), Properties 1–2, and universal prefix dominance | `loneMaxDist`, `loneMaxDist_maximizes`, `prop_policy_structure`, `linfMaxDist`, `linfMaxDist_maximizes`, `prop_linf_policy_structure`, `lemma_big_F_positive_l1`, `lemma_big_F_positive_linf` | `LpAlgorithms.lean` |
| Appendix B.1.2–B.1.4: RMC contraction & convergence (Lemmas 9–11), cumulative-gap potential, sandwich bounds, halving window, Claim 1, and combinatorial lemma | `lemma_contractive_value_iteration`, `lemma_optimal_value_upper_bound_rmc`, `lemma_consecutive_policy_iteration_bound`, `lemma_potential_nonnegative_rmc`, `lem_lower_bound`, `lem_upper_bound`, `lem_value_contraction`, `lemma_subaction_not_repeat`, `clm_lin_ind`, `lemma_combinatorial_lemma` | `Theorem2.lean` |
| **Theorem 2** (Strongly polynomial `RMC-PI` for $L_1$ and $L_\infty$ RMCs) | `thm_strongly_poly_l1`, `thm_strongly_poly_linf`, `thm_strongly_poly`, `witness_theorem2_nonvacuous` | `Theorem2.lean` |
| Appendix C.1: $p$-ROOT-SUM, $(p/q)$-ROOT-SUM, greedy $p$-th powers, and complexity equivalence (Lemmas 12–15) | `RootSum`, `PRootSum`, `PQRootSum`, `PRootSumClass`, `lem_kp_reduction`, `greedyPowers`, `lem_greedy_powers`, `lem_pq_reduction`, `lem_p_pq_complexity` | `RootSum.lean` |
| Appendix C.2: Rational `DiscRMCLp`, gadget RMC, absorbing values, Hölder duality, and $L_q$ norm (Lemmas 16–18) | `DiscRMCLpInstance`, `encDiscRMCLp`, `DiscRMCLp`, `buildGadgetInstance`, `pqRootSumToDiscRMCLp`, `lem_absorbing_values`, `lem_holder_lp`, `lem_reward_norm_q` | `LpGadget.lean` |
| **Theorem 3, Item 1** ($p$-ROOT-SUM-hardness of `DiscRMCLp`) | `computableInPolyTime_pqRootSumToDiscRMCLp`, `pqRootSumToDiscRMCLp_mem_iff`, `polyTimeReducible_PRootSum_DiscRMCLp`, `thm_lp_comp_class_hard` | `LpHardness.lean` |
| Appendix C.3: Polynomial uncertainty constraints, KKT system, and combined Bellman–KKT system $\Sigma$ (Lemmas 19–21) | `LpUncertaintyPolyConstraints`, `lem_uncertainty_poly`, `StateKktPolySystem`, `lem_kkt_poly`, `CombinedSystemSigma`, `lem_unique_system` | `KktSystem.lean` |
| Appendix C.3: Multi-tape Turing machine ETR formula emitter | `checkIsValid`, `computableInPolyTime_checkIsValid`, `discRMCLpToETR`, `computableInPolyTime_discRMCLpToETR` | `EtrEmitter.lean` |
| **Theorem 3, Item 2 & Unified Classification** ($\exists\mathbb{R}$ membership and combined statement) | `discRMCLpToETR_mem_ETR_iff`, `thm_lp_comp_class_etr`, `thm_lp_comp_class`, `witness_theorem3_nonvacuous` | `Theorem3.lean` |

## Formalization Notes

- **Greedy $p$-th power decomposition runtime (Lemma 13, `lem_greedy_powers`)**: The source
  statement of Lemma 13 mentions $O(\log n)$ running time, whereas its proof and the downstream
  hardness reductions only require polynomial time in the binary encoding length $O(\log n)$ of $n$
  together with $O(\log \log n)$ terms. In `Papers/arxiv_2605_07459/RootSum.lean`,
  `lem_greedy_powers` proves the exact positive $p$-th power decomposition, the $O(\log \log n)$
  term-count bound, and multi-tape Turing machine polynomial-time computability
  (`ComputableInPolyTime`).
- **Theorem 2 statement conventions (`thm_strongly_poly`, `thm_strongly_poly_l1`, `thm_strongly_poly_linf`)**:
  - The source statement of Theorem 2 contains an apparent copy-paste clause from Theorem 1
    referring to "two calls to a solver of Problem $\mathsf{DiscRMC}$" per iteration. Since
    Theorem 2 solves $\mathsf{DiscRMC}$ directly via `RMC-PI` using the greedy solvers `Lone-Max`
    and `Linf-Max` (without invoking an external $\mathsf{DiscRMC}$ oracle), the formalization
    omits this clause and states the `RMC-PI` iteration bound directly.
  - The public theorems `thm_strongly_poly`, `thm_strongly_poly_l1`, and `thm_strongly_poly_linf`
    in `Papers/arxiv_2605_07459/Theorem2.lean` quantify the leading constant per fixed discount
    factor (`∀ γ ∈ (0, 1), ∃ C > 0, ...`), reflecting the constant-$\gamma$ regime; the
    underlying $\gamma$-uniform non-asymptotic iteration bound is established internally in
    `Theorem2.lean` (`structured_rmc_pi_terminates`).
- **Conservative tie-breaking and explicit hypotheses in `RMDP-PI` and `RMC-PI`**:
  In `Papers/arxiv_2605_07459/Defs.lean`, the policy-improvement step predicates
  (`RMDP.IsConservativeGreedyStep` and `RMC.IsConservativeGreedyStep`, used in
  `RMDP.IsPolicyIterationRun` and `RMC.IsPolicyIterationRun`) adopt conservative tie-breaking: at
  each state, the current action or transition distribution is retained whenever it already achieves
  the Bellman optimum, guaranteeing well-defined termination on ties without affecting correctness
  or iteration bounds. Additionally, `Theorem1.lean` makes explicit the standard assumptions
  $\gamma \in (0, 1)$ and the non-termination premise $v^{\sigma^l} \neq v^*$ used in the proof of
  Lemma 6 (`lemma_action_elimination`).

## Shared `PaperLib` and Upstream Complexity Foundations

General paper-independent foundations developed or reused in this formalization:

- `PaperLib.MarkovDecision` (`PaperLib/Probability/MarkovProcess/RobustMDP.lean`): row-stochastic
  resolvent theory $(I - \gamma P)^{-1}$, compact-uncertainty `RobustMarkovChain` and
  $(s, a)$-rectangular `RobustMDP` Bellman contraction (`ContractingWith`), existence/uniqueness of
  fixed points, and positional policy attainment.
- `PaperLib.AdditiveCombinatorics` (`PaperLib/Combinatorics/Additive/BoundedSubsetSums.lean`):
  bounded-coefficient subset sums and Siegel-type dyadic scale pigeonhole bounds.
- `Cslib.Complexity` & `Turing.MultiTapeTM` (`CslibFrontier`): multi-tape Turing machine
  polynomial-time computability (`ComputableInPolyTime`), many-one reductions (`PolyTimeReducible`,
  `PolyTimeHard`), existential real arithmetic (`Term`, `Formula`, `ETR`, `ExistsReal`), and
  Farkas' lemma (`Matrix.not_exists_mulVec_le_iff`).
