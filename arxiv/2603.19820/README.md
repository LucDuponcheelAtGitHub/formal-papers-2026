# Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores (`arXiv:2603.19820`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elvio G. Amparore, *"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"* (`arXiv:2603.19820`).

## Source & Attribution

- **Title**: *Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores*
- **Author(s)**: Elvio G. Amparore
- **Copyright**: Copyright © 2026 Elvio G. Amparore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.19820 (`arXiv:2603.19820v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all compiled mathematical definitions, algorithms, propositions, theorems, lemmas, examples, and remarks in `main.tex` (Sections 3–6 and Appendices A–B). All declarations live in `namespace Papers.arxiv_2603_19820` and are exported by `Papers/arxiv_2603_19820.lean`.

### Upstream Libraries Reused

- `Mathlib`: finite sets, linear orders, lexicographic products (`Mathlib.Order.Prod.Lex.Basic`), `WithBot`/`WithTop`, `ZMod`, `Nat.log`, and asymptotics.
- `Cslib.Algorithms.Lean.TimeM`: exact operation-count complexity monad `TimeM ℕ`.
- `CslibFrontier.DataStructure.BPlusTree.{Basic,Height,Lookup,Insert,Erase.Basic}`: underlying B+-tree well-formedness (`IsWF`, `Occupied`, `Balanced`, `Separated`, `SearchInvariant`), logarithmic height upper bound (`IsWF.height_le_log`), and verified `insert` / `erase` operations inherited via the forgetful homomorphism `AugBPlusTree.toBPlusTree`.
- `CslibFrontier.Foundations.Data.List.SortedAssoc`: sorted association list specification model (`List.IsSortedAssoc`, `Cslib.SortedAssoc.{insert,erase}`).
- `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound`: uniform asymptotic complexity specification (`Cslib.CostIsBigO`).

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2603_19820.lean` | Root export module re-exporting all submodules. |
| `Papers/arxiv_2603_19820/Model.lean` | Definitions 3.1–3.9 (`Bound`, `rangeSlice`, `localSymmDiff`, `summary`, `RangeAggregate`, `SoundSkip`, `setRank`, `setSelect`, `BalancedPartition`, `RSOS`, `TimedRSOS`), Appendix A concrete example, and Section 6.1 Negentropy model. |
| `Papers/arxiv_2603_19820/Protocol.lean` | Algorithm 1 (`respond`, `respondM`), Algorithm 2 (`splitByRank`, `splitByRankM`, `normalizeCuts`), rank-quantile partition equivalence, and generic single-step responder cost bounds. |
| `Papers/arxiv_2603_19820/Reconciliation.lean` | Definition B.1 (`ReconTree` and counters `Q, I, L, L_skip, L_id, K`), Equation (1) (`eq:tree-basic`), terminating `runRBSR` for `b ≥ 2, t ≥ 1`, and Proposition 4.1 (`prop:correctness`). |
| `Papers/arxiv_2603_19820/AugBPlusTree.lean` | Definition 5.1 (`AugBranch`, `AugBPlusTree`, `AugBPlusStore`, `CacheValid`, `IsWF`, `StoreInv`), `sizeM`, two-sided height bounds (`h = Θ(log_B n)`), and `O(h)` `rankM` and `selectM`. |
| `Papers/arxiv_2603_19820/AugBPlusTreeRange.lean` | Two-boundary `aggregateM` (`O(B h)` / `O(h)`) and `enumerateM` (`O(B h + k)` / `O(h + k)`). |
| `Papers/arxiv_2603_19820/AugBPlusTreeInsert.lean` | Aggregate-aware leaf/node splitters (`ofLeafM`, `ofNodeM`) and dynamic `insertStoreM` (`O(B h)` / `O(h)`). |
| `Papers/arxiv_2603_19820/AugBPlusTreeUpdate.lean` | Dynamic `deleteStoreM` (`O(B h)` / `O(h)`), `augBPlusTreeTimedRSOS`, `augBPlusTreeRSOS`, and Theorem 5.2 (`thm:bptree-rsos`). |
| `Papers/arxiv_2603_19820/Bounds.lean` | Appendix B Lemma B.2 (`lem:single-step-cost`), Theorem B.3 (`thm:execution-sensitive-cost` and bounded-threshold `eq:qh-bound`), and Remark B.4 (bilateral local work with linear-time `sortedSymmDiffM`). |
| `Papers/arxiv_2603_19820/Witnesses.lean` | Concrete non-degenerate joint non-vacuity witnesses over multi-level (`height ≥ 2`) aggregate-augmented B+-trees and a complete two-peer RBSR execution. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2603_19820.*`) |
|---|---|
| Def 3.1 (Ordered universe) | `Bound`, `Bound.ofKey` |
| Def 3.2 (Replica state & range slice) | `rangeSlice`, `card_rangeSlice_split` |
| Def 3.3 (Reconciliation instance `Δ`, `Δ_{l,u}`) | `localSymmDiff`, `localSymmDiff_bot_top`, `localSymmDiff_eq_symmDiff` |
| Def 3.4 (Element-summary monoid `(M, ⊕, 0_M)`) | `summary`, `summaryList`, `summary_union_of_lt`, `summary_eq_sum` |
| Def 3.5 (Range aggregate `A(S)`) | `RangeAggregate`, `rangeAggregate`, `rangeAggregate_union_of_lt`, `rangeAggregate_rangeSlice_split` |
| Def 3.6 (Range comparison map & sound skips) | `SoundSkip`, `SoundSkip.eq_of_fp_eq` |
| Def 3.7 (Rank & select) | `setRank`, `setSelect`, `setSelect?`, `setRank_setSelect` |
| Def 3.8 (Balanced `b`-partition & quantile equiv.) | `BalancedPartition`, `balancedPartitionOfQuantiles`, `canonicalBalancedPartition` |
| Def 3.9 (RSOS interface) | `RSOS`, `TimedRSOS`, `TimedRSOS.toRSOS` |
| Alg 1 (`Respond`, `alg:rbsr-step`) | `Response`, `respond`, `respondM`, `time_respondM_le_{skip,idList,split}` |
| Alg 2 (`SplitByRank`, `alg:split-by-rank`) | `normalizeCuts`, `splitByRank`, `splitByRankM`, `splitByRank_spec`, `splitByRank_child_balanced`, `splitByRank_child_card_lt` |
| Termination (`b ≥ 2, t ≥ 1`) | `runRBSR`, `runRBSR_valid` |
| Prop 4.1 (`prop:correctness`) | `reconTree_correct`, `runRBSR_correct` |
| Def 5.1 (Aggregate-augmented B+-tree) | `AugBranch`, `AugBPlusTree`, `AugBPlusStore`, `AugBPlusTree.CacheValid`, `AugBPlusTree.IsWF`, `AugBPlusTree.StoreInv` |
| Thm 5.2 (`thm:bptree-rsos`) | `augBPlusTreeTimedRSOS`, `augBPlusTreeRSOS`, `theorem_5_2_exact`, `theorem_5_2_{rank,select,aggregate,enumerate,insert,delete}_isBigO` |
| Sec 6.1 (Negentropy record & monoid model) | `NegentropyKey`, `negentropyPhi` |
| Example A.1 (`sec:example:rangeaggr`) | `ExampleKey`, `examplePhi`, `exampleReplica`, `example_rangeSlice_eq`, `example_rangeAggregate_eq` |
| Def B.1 (`def:reconciliation-tree`) | `Peer`, `ReconTree`, `ReconTree.{numQueries,numInternal,numLeaves,numSkipLeaves,numIdListLeaves,totalEnumerated}` |
| Eq. (1) (`eq:tree-basic`) | `ReconTree.numLeaves_le_of_branching`, `ReconTree.numQueries_le_of_branching` |
| Lem B.2 (`lem:single-step-cost`) | `lemma_B_2_{skip,idList,split}`, `lemma_B_2_{skip,idList,split}_isBigO` |
| Thm B.3 (`thm:execution-sensitive-cost` & `eq:qh-bound`) | `theorem_B_3_{peer,total,simplified,bQh,bounded_threshold}_exact`, `theorem_B_3_{main,simplified,fixed_b,bounded_threshold}_isBigO` |
| Remark B.4 (Receiver-side work at `IdList`) | `sortedSymmDiffM`, `ret_sortedSymmDiffM_toFinset`, `time_sortedSymmDiffM_le`, `remark_B_4_bilateral_exact`, `remark_B_4_bilateral_isBigO` |
| Non-vacuity witnesses | `witness_multilevel_store`, `witness_rbsr_execution` |
