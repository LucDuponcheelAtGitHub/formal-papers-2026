# Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure Modes (`arXiv:2610.14413`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, conditional error bounds, continuation-gap
decomposition, label-informed development oracle optimality, and exact finite discrete construction
from Shihua Yu, Yanzhi Wang, and Tianchi Chen, *Coarse-Graining Recursive Expert Computation:
Continuation-Relative Interfaces and Failure Modes* (`arXiv:2610.14413`).

## Source & Attribution

- **Title**: *Coarse-Graining Recursive Expert Computation: Continuation-Relative Interfaces and Failure Modes*
- **Author(s)**: Shihua Yu, Yanzhi Wang, Tianchi Chen
- **Copyright**: Copyright © 2026 Shihua Yu, Yanzhi Wang, Tianchi Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14413 (`arXiv:2610.14413v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2610_14413` and are re-exported by
[`Papers/arxiv_2610_14413.lean`](Papers/arxiv_2610_14413/).

1. **[`Defs.lean`](Papers/arxiv_2610_14413/Defs.lean)** — Core definitions on canonical Mathlib carriers:
   - Total variation discrepancy `tvDist` ($D(q, p) = \frac{1}{2}\|q - p\|_1$ on $\mathbb{R}^E$)
     with metric/invariance/convexity API.
   - Two-parameter discrete teacher transition `discreteTransition` ($\Psi_{j,m}$).
   - Discrete routing mass `routeMass` ($A_I$), step-averaged occupancy `occupancy` ($Q_I$), and
     dropped capacity mass `droppedMass` ($D_I$).
   - Order-sensitive adjacent-pair signature `OrderedSignature`
     ($S_I^{(1)} = (n_I, A_I, B_I, \ell_I, r_I, D_I)$), concatenation `OrderedSignature.compose`,
     and normalized transition matrix `OrderedSignature.normTransition` ($C_I$).
   - Frozen-model continuation loss `sqLoss` ($\frac{1}{2}\|o - y\|_2^2$ on
     `EuclideanSpace ℝ (Fin d)`), offline minimum loss `minLoss`, router regret `regret`,
     `fixedActionTerm`, and `reallocationTerm`.

2. **[`Signatures.lean`](Papers/arxiv_2610_14413/Signatures.lean)** — Routing summaries, process/cocycle laws, closure,
   and continuous phase decomposition (`main.tex` Appendix A.1, A.3.1):
   - Two-parameter process law `discreteTransition_add` and autonomous specialization
     `discreteTransition_autonomous` (`eq:process-law`, `main.tex:451-454`).
   - Discrete occupancy simplex membership `occupancy_mem_stdSimplex` / `occupancyStdSimplex`,
     capacity-drop mass identity `occupancy_sum_eq_one_sub_dropped`, and discrete/trajectory
     cocycle laws `discrete_occupancy_cocycle`, `discrete_trajectory_occupancy_cocycle`
     (`eq:occupancy-discrete`, `eq:cocycle`, `main.tex:458-475`).
   - Continuous occupancy `contOccupancy`, simplex membership `contOccupancy_mem_stdSimplex` /
     `contOccupancyStdSimplex`, and continuous cocycle law `contOccupancy_cocycle`
     (`eq:occupancy`, `eq:cocycle`, `main.tex:464-475`).
   - Non-commutativity / order-erasure counterexample `order_erasure_counterexample`
     (`prop:order`, `main.tex:124, 477-478`).
   - Adjacent-pair signature concatenation `OrderedSignature.ofNonemptyList_append`, associativity
     `OrderedSignature.compose_assoc`, normalized transition cocycle
     `OrderedSignature.normTransition_compose` / `OrderedSignature.normTransition_ofNonemptyList_append`,
     distinction of $A \circ B$ vs. $B \circ A$ (`orderedSignature_distinguishes_AB_BA`), and
     non-injectivity on longer sequences (`orderedSignature_not_injective`)
     (`eq:ordered-signature`, `eq:ordered-compose`, `eq:transition-cocycle`, `main.tex:479-500`).
   - Omitted-history / closure lower bound `closure_omitted_history_lower_bound`
     (`prop:closure`, `main.tex:590-596`).
   - Continuous phase decomposition `condAvgField`, `phase_decomp_integral_ae`,
     `phase_decomp_integral`, `phase_decomp_ftc`, and non-vacuity witness
     `phase_decomp_nonvacuity` (`eq:phase-decomp`, `main.tex:597-606`).

3. **[`ErrorBounds.lean`](Papers/arxiv_2610_14413/ErrorBounds.lean)** — Error propagation, mixture perturbation,
   identifiability, top-$k$ stability, and executed-support TV floor (`main.tex` Appendix A.3.2–A.3.5):
   - Two-interval state composition error bound `two_interval_state_error_bound`
     (`prop:state-bound`, `eq:state-bound`, `main.tex:608-624`).
   - Sequential $N$-step error propagation `sequential_error_bound_sum`,
     `sequential_error_bound_eq_one`, `sequential_error_bound_ne_one`, and
     `sequential_trajectory_error_bound` (`prop:sequential`, `main.tex:626-633`).
   - Two-interval route-summary TV bound `two_interval_route_error_bound`
     (`prop:route-bound`, `eq:route-bound`, `main.tex:635-645`).
   - Pointwise and continuous integrated mixture perturbation bounds `mixture_perturbation_bound`
     and `mixture_perturbation_integral_bound` (`prop:mixture`, `eq:mixture-bound`,
     `main.tex:646-653`).
   - Expert-allocation non-identifiability `nonidentifiability_of_nullspace`, rank-nullity
     existence `exists_nullspace_direction_of_gt`, combined criterion `nonidentifiability_of_gt`,
     and optimal fixed calibration alignment `exists_optimal_calibration_alignment`
     (`lem:identifiability`, `eq:fixed-alignment`, `main.tex:655-671`).
   - Top-$k$ logit stability margin `topk_margin_stability`,
     `topk_margin_stability_of_sorted_gap`, threshold sharpness `topk_margin_sharp`, and full-bank
     case `topk_full_bank` (`prop:topk`, `main.tex:672-678`).
   - Executed-expert counting bound `executed_experts_card_le` and exact executed-support TV floor
     with attainment `tvDist_ge_tail_mass_of_support_card_le`,
     `exists_sparse_simplex_attaining_tvDist_floor`, `isLeast_tvDist_sparse_simplex`, and
     `executed_support_tvDist_floor` (`prop:support-floor`, `eq:support-floor`,
     `main.tex:680-686`).

4. **[`ContinuationGap.lean`](Papers/arxiv_2610_14413/ContinuationGap.lean)** — Exact continuation-gap decomposition,
   uniform fidelity bounds, and label-informed oracle optimality (`main.tex` Section 2.3,
   Appendix A.4, Appendix C.3.1):
   - Exact decompositions `continuation_gap_eq_fixedAction_add_reallocation`,
     `continuation_gap_eq_minLoss_add_regret`, and `continuation_gap_reverse_decomposition`
     (`fmt:continuation-decomposition`, `eq:replacement-reallocation`, `eq:continuation-regret`,
     `main.tex:176-182, 711-721`).
   - Uniform-fidelity bounds `abs_minLoss_sub_le`, `abs_continuation_gap_sub_regret_diff_le`,
     `abs_fixedActionTerm_le`, `abs_continuation_gap_le_of_eq_action`, and
     `abs_reallocation_sub_regret_diff_le` (`eq:continuation-bound`, `main.tex:185, 724-739`).
   - Euclidean squared-loss identity `sqLoss_sub_eq_inner_add_half_sq`, Cauchy–Schwarz bound
     `abs_sqLoss_sub_le`, and combined bound `continuation_bound_of_euclidean_output_bound`
     (`main.tex:185, 730-735`).
   - Exact continuation-input equality `continuation_gap_eq_zero_of_eq_inputs`, non-sufficiency
     counterexample `response_match_not_sufficient_for_zero_gap`, and cost-augmented extension
     `cost_augmented_continuation_gap_decomposition` /
     `abs_cost_augmented_continuation_gap_sub_regret_diff_le` (`main.tex:185, 737-742`).
   - Label-informed $k$-of-$N$ development oracle optimality `oracleEmpiricalLoss_eq_meanFine_add_sum_diff`,
     `oracle_headroom_le`, and `oracle_headroom_isLeast` (`eq:utility-oracle`, `main.tex:833-838`),
     with non-degenerate witnesses `continuation_bound_of_euclidean_output_bound_witness` and
     `oracle_headroom_isLeast_witness`.

5. **[`DiscreteConstruction.lean`](Papers/arxiv_2610_14413/DiscreteConstruction.lean)** — Exact finite combinatorial
   construction (`main.tex` Section 2.2, Appendix B `app:scale-k-r-sealed`):
   - Cardinalities `card_multiBlockInput`, `card_multiBlockInput_k234` ($2^{3k} = 64, 512, 4096$),
     and `card_blockPolicy` ($3^4 = 81$).
   - Exact multi-block factorization over independent fair bits (`expectedRisk_eq_avg_singleBlockRisk`,
     `expectedFee_eq_base_add_sum_singleBlockCallRate`, `expectedRisk_shared`, `expectedFee_shared`).
   - Exact optimality for all $k \ge 1$: Arm C (`armC_min_zeroRisk_fee_isLeast`), Arm B tie
     (`armB_min_zeroRisk_fee_isLeast`), Arm G & Arm AE (`armG_min_zeroRisk_fee_isLeast`,
     `armAE_expectedFee`), Arm G constrained minimum risk $1/4$ under Arm C's zero-risk fee budget
     (`armG_min_risk_under_armC_budget_isLeast`), Arm S zero-risk tie
     (`armS_min_zeroRisk_fee_isLeast`), Arm AS STOP-only minimum risk $1/4$
     (`armAS_min_risk_isLeast`), strict risk–fee frontier separation of Arm S over Arm C at $k = 2$
     (`armS_strictly_improves_frontier_k2`), and exact numerical verification of criteria G1, G2,
     and G3 for $k \in \{2, 3, 4\}$ (`prespecified_criteria_G1_G2_G3_k234`).

## Scope Notes

All mathematical definitions, identities, bounds, and combinatorial constructions proved in
`main.tex` (Sections 2.2–2.3 and Appendices A, B, and C.3.1) are formalized without `sorry` under
standard Lean axioms. Empirical training and evaluation sections (synthetic eight-expert neural
network experiments and GPT-2 / Qwen3 language-model evaluations in Sections 3–5 and Appendices
C.1–C.2, C.4–C.9, D–E) report experimental protocols and numerical measurements rather than
mathematical theorems and are therefore outside the theorem-formalization scope.
