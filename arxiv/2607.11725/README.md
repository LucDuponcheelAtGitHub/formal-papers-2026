# SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in PPVC Module Factories

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, constructive rollout dynamics, admissible
lower-bound theory, feature-normalization and pooling-set invariance theorems, and reactive
rescheduling stability metrics of **`arXiv:2607.11725v2`**.

## Source & Attribution

- **Title**: *SLAB: Time-Lag-Aware Deep Reinforcement Learning for Flexible Job-Shop Scheduling in PPVC Module Factories*
- **Author(s)**: Ziheng Zhang, Dhivya Dharshini Kannan, Wei Zhang
- **Copyright**: Copyright © 2026 Ziheng Zhang, Dhivya Dharshini Kannan, Wei Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11725 (`arXiv:2607.11725v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constructive algorithms, propositions, and analytical arguments in
Sections III, IV, V-D, and VI-D of `arXiv:2607.11725v2` (including Figure 2, Figure 3, Algorithm 1,
and Table IX) are formalized inside `namespace Papers.arxiv_2607_11725` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom or megatheorem axioms and zero
assumed open conjectures. Empirical PPVC benchmark generation presets, CP-SAT runtime statistics,
and multi-seed PPO training tables in Sections V and VI-A through VI-E (aside from the reactive
change metric and stability objective in Section VI-D and Table IX) are experimental evaluations
rather than mathematical theorems and are outside formalization scope.

## Section-to-Module Mapping

| Paper Location (`arXiv:2607.11725v2`) | Mathematical Content | Lean 4 Module & Key Declarations |
|:--- |:--- |:--- |
| Section III-A, Equations (1)–(2), Table I (`notation_table.tex`) | FJSP-TL formulation (`O_{i,j}`, eligible stations `\mathcal{M}_{i,j}`, finish-start lag precedence `s_{i,j+1} ≥ c_{i,j} + ℓ_{i,j}`, job-blocking machine-free station capacity `[s_{i,j}, c_{i,j})`), reduction to classical FJSP at `ℓ ≡ 0`, and comparison with inflated processing times `p + ℓ` | `Papers/arxiv_2607_11725/Basic.lean`: `FJSPInstance`, `Schedule`, `Schedule.SatisfiesLagPrecedence`, `Schedule.SatisfiesMachineCapacity`, `Schedule.IsFeasible`, `Schedule.IsInflatedFeasible.isFeasible`, `Schedule.isInflatedFeasible_iff_isFeasible_of_lag_zero` |
| Section III-A, Figure 2 (`fig_gantt_semantics.tex`) | Two-module, two-station Gantt separation proving strict station-side (`6 < 9`) and factory-wide (`8 < 9`) makespan inflation under `p + ℓ` versus FJSP-TL | `Papers/arxiv_2607_11725/Basic.lean`: `ganttInstance`, `ganttInflatedSchedule`, `ganttJobBlockingSchedule`, `ganttJobBlockingSchedule_strict_saving` |
| Section IV-A (`Equation (3)`), Section V-D, & Algorithm 1 (`alg_rollout.tex`, lines 9–10, 24–28) | Lag-aware constructive rollout state (`ρ_i ← c_{i,j} + ℓ_{i,j}`, `free_k ← c_{i,j}`), step-by-step feasibility invariant, and frozen-assignment right-shift repair | `Papers/arxiv_2607_11725/Basic.lean`: `RolloutState`, `RolloutState.step`, `RolloutState.Invariant.step`, `RolloutState.isFeasible_of_complete`, `executeDispatchTrace`, `rightShiftRepair`, `isFeasible_rightShiftRepair` |
| Section IV-B, Equation (4) (`main.tex:474–477`), & Proposition 1 (`main.tex:487–491`) | Recursive lag-augmented completion-time lower bound `\hat{c}_{i,j}`, aggregate bound `\hat{C}_{\max}`, admissibility `\hat{C}_{\max} ≤ C_{\max}` on every feasible completion (unconditionally via `IsCompletion` at `t = 0` and with decision clock `t ≥ 0` via `IsCompletionAt`), terminal tightness `\hat{C}_{\max} = C_{\max}`, dominance over the lag-free bound `\hat{C}^{\mathrm{free}}_{\max} ≤ \hat{C}_{\max}`, and strict tightening `5 < 8` on `ganttInstance` | `Papers/arxiv_2607_11725/LowerBound.lean`: `PartialSchedule`, `PartialSchedule.IsCompletion`, `PartialSchedule.IsCompletionAt`, `PartialSchedule.isCompletionAt_ofRolloutState_trace`, `PartialSchedule.opLowerBound`, `PartialSchedule.makespanLowerBound`, `PartialSchedule.makespanLowerBound_le_makespan_of_isCompletion`, `PartialSchedule.makespanLowerBound_le_makespan`, `PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`, `PartialSchedule.lagFreeMakespanLowerBound_le_makespanLowerBound`, `PartialSchedule.ganttInstance_lagFree_strictly_looser` |
| Section IV-B & Algorithm 1 (`alg_rollout.tex`, lines 31–34) | Telescoping dense PPO reward `r_t = \hat{C}_{\max}(s_t) - \hat{C}_{\max}(s_{t+1})` with undiscounted (`γ = 1`) return `\hat{C}_{\max}(s_0) - C_{\max}`, and auxiliary zero-preserving positive scale equivariance of `\hat{C}_{\max}` | `Papers/arxiv_2607_11725/LowerBound.lean`: `stepReward`, `sum_stepReward_eq_sub_makespan`, `PartialSchedule.makespanLowerBound_scale` |
| Algorithm 1 (`alg_rollout.tex`, lines 14–16), Table I, & Section IV-E (`main.tex:571–576`) | Static (`\eta^{\mathrm{lag}}`) and clipped remaining in-flight (`\eta^{\mathrm{rem}}`) lag channels, per-channel `z`-normalization via `NeuralNetwork.layerNorm`, and exact channel-append invariance | `Papers/arxiv_2607_11725/PoolingInvariance.lean`: `clipLag`, `staticLagChannel`, `remLagChannel`, `remLagChannel_bounds`, `channelZNorm`, `channelZNorm_append_left` |
| Algorithm 1 (`alg_rollout.tex`, lines 16–22), Figure 3 (`fig_architecture.tex`), & Section IV-E (`main.tex:577–582`) | Node-liveness gate `\lambda_u = \mathbf{1}[\mathrm{row}_u \neq \mathbf{0}]`, nonzero-averaging pool, pre-attention and post-attention pooling-set invariance across stacks of canonical `NeuralNetwork.MultiHeadAttention` blocks, and failure witness without gating | `Papers/arxiv_2607_11725/PoolingInvariance.lean`: `livenessIndicator`, `nonzeroPoolSet`, `nonzeroPool`, `concatGatedEmbedding`, `nonzeroPoolSet_concatGatedEmbedding`, `LocalAttentionLayer.evalStack_eq_zero_of_isolated`, `pooling_set_invariance_post_attention`, `unmasked_embedding_breaks_pooling_invariance`, `exists_nontrivial_post_attention_pooling_witness` |
| Section VI-D (`main.tex:1080–1092`) & Table IX, note `b` (`main.tex:1158–1159`) | Reactive rescheduling change count (`machineReassignmentCount + startTimeShiftCount`), stability-aware objective `C_{\max} + w \cdot \mathrm{changes}`, and zero machine reassignments under right-shift repair | `Papers/arxiv_2607_11725/PoolingInvariance.lean`: `IsOperationChanged`, `machineReassignmentCount`, `startTimeShiftCount`, `scheduleNervousness`, `stabilityObjective`, `machineReassignmentCount_rightShiftRepair_eq_zero` |

## Formalization Notes

The Lean 4 formalization preserves the mathematical statements and intent of `arXiv:2607.11725v2`
while making explicit the following conventions and architectural hypotheses in the formal
signatures:

1. **Proposition 1 — Equation (4) and Residual Decision-Clock Generalization (`LowerBound.lean`)**:
   In Section IV-B (`Equation (4)`, `main.tex:474–477`) and `Proposition 1` (`main.tex:487–491`),
   the recursive lower bound is defined without a decision clock (`t = 0`), where unscheduled
   operations use `\hat{c}_{i,0} = \min_k p_{i,0,k}` (matching the 1-indexed convention
   `\hat{c}_{i,0} = \ell_{i,0} = 0`) and `\hat{c}_{i,j} = \hat{c}_{i,j-1} + \ell_{i,j-1} + \min_k p_{i,j,k}`.
   `PartialSchedule` generalizes this to an arbitrary decision instant `t ≥ 0`
   (`PartialSchedule.decisionTime`), at which `PartialSchedule.opLowerBoundAux` propagates
   `max (·) ps.decisionTime` and `PartialSchedule.IsCompletionAt` requires
   `ps.decisionTime ≤ sched.startTime i j` on unscheduled operations. At `ps.decisionTime = 0`,
   this reduces identically to literal `Equation (4)`
   (`PartialSchedule.opLowerBound_zero_of_unscheduled_of_decisionTime_eq_zero`,
   `PartialSchedule.opLowerBound_succ_of_unscheduled_of_decisionTime_eq_zero`) and unconditional
   feasible completions `PartialSchedule.IsCompletion`
   (`PartialSchedule.isCompletionAt_iff_isCompletion_of_decisionTime_eq_zero`,
   `PartialSchedule.makespanLowerBound_le_makespan_of_isCompletion`), with both admissibility
   and terminal tightness (`PartialSchedule.makespanLowerBound_eq_makespan_of_isComplete`)
   holding unconditionally.

2. **Algorithm 1 / Section IV-E — Post-Attention Zero-Preservation and Live-Node Non-Vanishing (`PoolingInvariance.lean`)**:
   (This liveness-gated pooling invariance property was presented as Proposition 2 in the initial
   preprint version and condensed into `Algorithm 1`, lines 16–22, and `Section IV-E` in `v2`.) Before attention, liveness-gated pooling-set invariance
   (`nonzeroPoolSet_concatGatedEmbedding`) holds unconditionally for all feature matrices `X` and
   embedding tables `E`. For the post-attention extension (`pooling_set_invariance_post_attention`)
   across stacks `layersBase` and `layersAug` of `LocalAttentionLayer` blocks (combining
   `NeuralNetwork.MultiHeadAttention`, residual connections, and coordinatewise feed-forward MLP
   layers `Y_u + ff2(act(ff1(Y_u)))`), two architectural hypotheses left implicit in the paper's
   description are stated explicitly:
   - *Zero-bias and zero-activation preservation (`LocalAttentionLayer.PreservesZero`)*: each
     layer block is assumed to have zero biases on the attention value and output projections
     (`IsLinearValueOutputMHA`: `(attn.heads k).wv.bias = 0` and `attn.wo.bias = 0`, while query
     and key projections `wq` and `wk` may carry arbitrary weights and biases), zero biases on
     `ff1` and `ff2` (`IsZeroBiasAffine`), and a zero-preserving activation (`act 0 = 0`,
     satisfied by ReLU, LeakyReLU, ELU, tanh, etc.). Combined with neighborhood-mask isolation on
     deleted nodes (`IsolatesDeleted deleted allowed`),
     `LocalAttentionLayer.evalStack_eq_zero_of_isolated` ensures that deleted zero rows remain
     identically `0` across arbitrary layer stacks, giving
     `∀ u ∈ deleted, outBase u = 0 ∧ outAug u = 0` as well as
     `Disjoint (nonzeroPoolSet outBase) deleted` and `Disjoint (nonzeroPoolSet outAug) deleted`
     unconditionally. Without `PreservesZero`, nonzero biases or `act 0 ≠ 0` can map an isolated
     deleted zero row to a nonzero post-attention vector.
   - *Live-node post-attention non-vanishing (`∀ u ∉ deleted, outBase u ≠ 0 ∧ outAug u ≠ 0`)*: the
     final clause of `pooling_set_invariance_post_attention` derives exact post-attention pooling-set
     equality (`nonzeroPoolSet outAug = Finset.univ \ deleted`,
     `nonzeroPoolSet outBase = Finset.univ \ deleted`, and
     `nonzeroPoolSet outAug = nonzeroPoolSet outBase`) under the explicit hypothesis that
     non-deleted (live) nodes retain nonzero post-attention activations in both networks, ruling out
     coincidental exact cancellation to `0` on a live node after residual or feed-forward updates.
     Non-vacuity with genuinely nonzero attention projections (`wq`, `wk`, `wv`, `wo`, plus nonzero
     `wq`/`wk` biases), nonzero ReLU MLP weights, and an asymmetric mask is certified explicitly in
     the theorem type of `exists_nontrivial_post_attention_pooling_witness`, and the necessity of
     liveness gating is proved in `unmasked_embedding_breaks_pooling_invariance`.

3. **Table IX, note `b` — Additive Reactive Change Count (`PoolingInvariance.lean`)**:
   In `arXiv:2607.11725v2` (`Table IX`, note `b`, `main.tex:1158–1159`), the reactive
   disruption change count is defined as station reassignments plus start-time shifts exceeding
   `1` h, counting an operation with both changes twice. `scheduleNervousness` implements this
   exact additive convention as `machineReassignmentCount remaining orig next + startTimeShiftCount
   remaining orig next thresh`, while `IsOperationChanged` records the underlying disjunction
   predicate.
