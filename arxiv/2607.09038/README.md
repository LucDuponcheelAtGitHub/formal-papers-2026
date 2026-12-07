# Optimal Metric Distortion for Learning-Augmented Matching on the Line (`arXiv:2607.09038`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Jabari Hastings and Marena Richter,
*Optimal Metric Distortion for Learning-Augmented Matching on the Line* (`arXiv:2607.09038`),
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal Metric Distortion for Learning-Augmented Matching on the Line*
- **Author(s)**: Jabari Hastings, Marena Richter
- **Copyright**: Copyright © 2026 Jabari Hastings, Marena Richter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09038 (`arXiv:2607.09038v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All cited auxiliary results used in the paper — including assortative optimality on the line
(`lem:assortative`, citing Filos-Ratsikas et al., 2025) and the matching-prediction robustness
lower bound `robustness_k(F) ≥ 3` (`cor:prediction-best-of-both`) — are proved directly in this
package without additional axioms.

## Upstream Reuse

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` carriers:

- `Cslib.GameTheory.RandomAssignment.Profile` (`CslibFrontier.GameTheory.RandomAssignment.Basic`)
  for strict ordinal preference profiles `σ : Fin n → Equiv.Perm (Fin n)`.
- `Cslib.Algorithms.Lean.StableMatching.Matching` (`CslibFrontier.Algorithms.Lean.StableMatching.Basic`)
  for perfect matchings `Equiv.Perm (Fin n)`.
- `Cslib.GameTheory.SocialChoice.WeakRanking` (`CslibFrontier.GameTheory.SocialChoice.Ranking`)
  for the recovered weak ordering `π_A` over agents.
- `Turing.MultiTapeTM.ComputableInPolyTime` and encodings `encList`, `encNat`, `encPair`,
  `encUnary` (`CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime` and
  `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.*`) for polynomial-time
  computability certificates of the item-order and weak agent-order recovery algorithms.

## Module Structure

- `Papers/arxiv_2607_09038.lean`: Root umbrella exporting all six submodules.
- `Papers/arxiv_2607_09038/Defs.lean`: 1D line metrics without collocation (`LineMetric`),
  ordinal preference consistency (`LineMetric.Consistent`), extreme/inlier/outlier sets, top-`k`
  cost (`topKCost`, `optTopKCost`), `ℝ≥0∞`-valued distortion (`distortion`, `instanceDistortion`,
  `consistency`, `robustness`), uncrossing (`uncrossing_topKCost_le`), and assortative optimality
  (`assortativeMatching_optimal`).
- `Papers/arxiv_2607_09038/OrderRecovery.lean`: Outlier geometry (`outlier_geometry`), inlier
  partition (`inlier_partition`), deterministic item-order recovery (`recoverItemOrder`,
  `sorted_items_order`, `recoverItemOrder_spec`), and weak agent-order recovery
  (`recoverWeakAgentOrder`, `recoverWeakAgentOrder_spec`).
- `Papers/arxiv_2607_09038/OrderRecoveryPolyTime.lean`: List-encoded implementations of both
  recovery algorithms, exact agreement with the `Fin n` definitions
  (`recoverItemOrderList_encodeProfile`, `recoverWeakAgentOrderList_encodeProfile`), and
  multi-tape Turing machine polynomial-time computability proofs
  (`recoverItemOrderList_computableInPolyTime`, `recoverWeakAgentOrderList_computableInPolyTime`).
- `Papers/arxiv_2607_09038/Cleanup.lean`: Algorithm 1 (`IsOrderMatchWithReservedOutliers`),
  internal assignments (`IsInternal`), block-count swap invariants (`block_counts_initial`,
  `block_counts_right_defect_swap`, `block_counts_left_defect_swap`), cleanup matching existence
  (`cleanup_matching_exists`), exterior dominance (`exterior_dominance_right`,
  `exterior_dominance_left`), pointwise 3-charging (`pointwise_charge_of_internal`), and the
  3-distortion upper bound (`reserved_outliers_topKCost_le`,
  `reserved_outliers_distortion_le_three`).
- `Papers/arxiv_2607_09038/LowerBounds.lean`: General prediction-augmented consistency
  (`predConsistency`, `agentLocConsistency`, `itemLocConsistency`), exact agent-location and
  item-location consistency lower bounds (`agent_locations_consistency_ge_three`,
  `item_locations_consistency_ge_three`), and the robustness lower bound (`robustness_ge_three`).
- `Papers/arxiv_2607_09038/Predictions.lean`: Algorithm 2 (`predictionOrderMatch`,
  `predictionMechanism`), Algorithm 1 membership
  (`predictionOrderMatch_isOrderMatchWithReservedOutliers`), adjacent-swap cost dominance
  (`predictionOrderMatch_topKCost_le_pred`), per-instance distortion bound
  (`prediction_order_match_distortion_le`), optimal `1`-consistency and `3`-robustness
  (`prediction_order_match_best_of_both`), and a concrete non-degenerate `n = 3` joint
  non-vacuity witness (`nondegenerate_three_agent_witness`).

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2607_09038`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Lemma (`lem:assortative`, L204–208) | `assortativeMatching_optimal`, `isOptimalFor_assortativeMatching` | `Defs.lean` |
| Lemma (`lem:uncrossing`, L224–229) | `uncrossing_topKCost_le` | `Defs.lean` |
| Algorithm 1 (`alg:reserved-outliers`, L264–287) | `IsOrderMatchWithReservedOutliers` | `Cleanup.lean` |
| Lemma (`lem:weak-item-order`, L291–294) | `recoverItemOrder`, `recoverItemOrder_spec`, `recoverItemOrderList_encodeProfile`, `recoverItemOrderList_computableInPolyTime` | `OrderRecovery.lean`, `OrderRecoveryPolyTime.lean` |
| Lemma (`lem:outlier-geometry`, L299–307) | `outlier_geometry` | `OrderRecovery.lean` |
| Lemma (`prop:weak-agent-order`, L317–329) | `recoverWeakAgentOrder`, `recoverWeakAgentOrder_spec`, `recoverWeakAgentOrderList_encodeProfile`, `recoverWeakAgentOrderList_computableInPolyTime` | `OrderRecovery.lean`, `OrderRecoveryPolyTime.lean` |
| Theorem (`thm:reserved-outliers`, L354–358) | `reserved_outliers_topKCost_le`, `reserved_outliers_distortion_le_three` | `Cleanup.lean` |
| Definition (internal assignment, L383–388) | `IsInternal` | `Cleanup.lean` |
| Proposition (`prop:cleanup`, L405–413) | `cleanup_matching_exists` | `Cleanup.lean` |
| Claim (`claim:exterior-dominance`, L481–485) | `exterior_dominance_right`, `exterior_dominance_left` | `Cleanup.lean` |
| Algorithm 2 (`alg:prediction-order-match`, L556–582) | `predictionOrderMatch`, `predictionMechanism` | `Predictions.lean` |
| Theorem (`thm:prediction-best-of-both`, L588–596) | `prediction_order_match_metric_distortion_le`, `prediction_order_match_distortion_le` | `Predictions.lean` |
| Corollary (`cor:prediction-best-of-both`, L687–689) | `prediction_order_match_best_of_both`, `robustness_ge_three` | `Predictions.lean`, `LowerBounds.lean` |
| Claim (`claim:partition`, L810–815) | `leftPartitionSet`, `rightPartitionSet`, `midPartitionSet`, `inlier_partition` | `OrderRecovery.lean` |
| Claim (`claim:sorted-items`, L847–850) | `orderedInliersFrom`, `sorted_items_order` | `OrderRecovery.lean` |
| Claim (`claim:block-counts`, L1041–1058) | `block_counts_initial`, `block_counts_right_defect_swap`, `block_counts_left_defect_swap` | `Cleanup.lean` |
| Claim (`claim:agent-locations-insufficient`, L1174–1180) | `agentLocConsistency`, `agent_locations_consistency_ge_three` | `LowerBounds.lean` |
| Claim (`claim:item-locations-insufficient`, L1355–1360) | `itemLocConsistency`, `item_locations_consistency_ge_three` | `LowerBounds.lean` |

## Modeling Notes

- **Extended nonnegative real codomain (`ℝ≥0∞`)**: `distortion`, `instanceDistortion`,
  `consistency`, `robustness`, and `predConsistency` are valued in `ℝ≥0∞` so that suprema over
  all consistent line metrics `d ∈ ρ(σ)` are exact (unbounded suprema equal `⊤` rather than
  defaulting to `0` as `sSup` over `ℝ` would).
- **Non-triviality hypotheses**: Theorems that quantify over a `k ∈ {1, ..., n}` take
  `1 ≤ k` and `k ≤ n`; theorems constructing a two-item lower-bound instance (`n ≥ 2`) take
  `2 ≤ n` explicitly (since for `n = 1` there is a unique perfect matching and distortion is
  identically `1`).
- **Joint non-vacuity**: `nondegenerate_three_agent_witness` (`Predictions.lean`) constructs a
  concrete 3-agent, 3-item line metric with a genuine outlier item, a multi-agent top-choice
  block, and distinct top choices satisfying the main hypotheses jointly.
