# On the Computation Rate of All-Reduce (`arXiv:2602.22482v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement-level discrepancies identified while formalizing Yufeng Zhou and Hua Sun, *On the Computation Rate of All-Reduce* (`arXiv:2602.22482v1`, `main.tex`), together with the compiling counterexamples and amended formulations in `Papers/arxiv_2602_22482/`.

### 1. Rooted MAC Tree Out-Degree Characterization (Section 3.2, Definition 1, Footnote 2)

- **Source location**: `main.tex`, Section 3.2, Definition 1 (*Rooted MAC Tree Network*) and Footnote 2 (lines 223–236).
- **Source statement**: Definition 1 specifies that for any $i \in [K]$ with $i \neq r$, there exists $i^* \in [K]$ such that $\beta_{i i^*} = 1$ and $\beta_{i j} = 0$ for all $j \neq i^*$, while Footnote 2 states that these $K - 1$ edges $i \to i^*$ automatically form a spanning tree because following $i \to i^*$ recursively produces a directed path from every $i \neq r$ to $r$.
- **Note**: For every $K \ge 3$, the literal out-degree condition (`HasOutDegOneExceptRoot` in [`TreesAndLP.lean`](Papers/arxiv_2602_22482/TreesAndLP.lean)) does not imply acyclicity or root reachability: non-root nodes can form a directed cycle disjoint from $r$.
- **Counterexample**: [`cyclicOutDegCounterexample`](Papers/arxiv_2602_22482/TreesAndLP.lean) on `Fin 3` with designated root `0` and unit-bandwidth edges `1 → 2` and `2 → 1` (all other links `0`):
  - `cyclicOutDegCounterexample_hasOutDegOneExceptRoot` proves it satisfies `HasOutDegOneExceptRoot cyclicOutDegCounterexample 0`.
  - `cyclicOutDegCounterexample_not_rootedMACTree` proves no `RootedMACTree (Fin 3)` realizes `cyclicOutDegCounterexample`.
  - `maxComputationRate_cyclicOutDegCounterexample` proves its All-Reduce computation rate over any finite field `F` is `0` (so it cannot achieve rate `1`).
- **Formalized statement**: `RootedMACTree` requires both `parent_root : parent root = root` and the explicit reachability invariant `reaches_root : ∀ v, ∃ k, parent^[k] v = root`, matching the paper's intended spanning-tree structure and under which Cayley's count $K^{K-1}$ (`card_rootedMACTree`) and pipelined rate $1$ (`one_le_maxComputationRate_rootedMACBC`) hold.

### 2. Mixed Cut-Edge Orientation in Combinations of $1$-MAC-BC Networks (Section 3.3, Theorem 3)

- **Source location**: `main.tex`, Section 3.3, Definition 4 (*1-MAC-BC Network*, lines 470–480) and Theorem 3 (lines 543–550).
- **Source statement**: Theorem 3 considers $U$ $1$-MAC-BC networks $\mathcal{N}_{MB}^1(\vec{\beta}_{MB}^1, i^* \to j^*), \dots, \mathcal{N}_{MB}^U(\vec{\beta}_{MB}^U, i^* \to j^*)$ sharing the same cut-edge $i^* \to j^*$ and asserts that $\mathcal{N}(\vec{\beta})$ with $\vec{\beta} = \sum_{u=1}^U \lambda_u \vec{\beta}_{MB}^u$ has computation rate $\sum_{u=1}^U \lambda_u$, arguing in the proof that $i^* \to j^*$ continues to be a cut-edge for $\mathcal{N}(\vec{\beta})$.
- **Note**: Section 3.3 defines $i^* \to j^*$ to be a cut-edge (`IsCutEdge`) if it is *either* the unique link leaving $i^*$ (`IsOutCutEdge`) *or* the unique link entering $j^*$ (`IsInCutEdge`). When one $1$-MAC-BC network has $i^* \to j^*$ as an outgoing cut-edge at $i^*$ and another has $i^* \to j^*$ as an incoming cut-edge at $j^*$, their linear combination need not have $i^* \to j^*$ as a cut-edge of either type, and the computation rate can strictly exceed $\sum_u \lambda_u$.
- **Counterexample**: On `Fin 3` with common cut-edge `0 → 1` (`OneMACBC.lean`):
  - [`oneMACBCCounterexample₁`](Papers/arxiv_2602_22482/OneMACBC.lean) (`0 → 1 : 1`, `1 → 2 : 10`, `2 → 0 : 10`, `2 → 1 : 10`) satisfies `IsOutOneMACBC` (hence `IsOneMACBC`) with cut-edge `0 → 1` (`isOutOneMACBC_counterexample₁`, `isOneMACBC_counterexample₁`).
  - [`oneMACBCCounterexample₂`](Papers/arxiv_2602_22482/OneMACBC.lean) (`0 → 1 : 1`, `0 → 2 : 10`, `1 → 2 : 10`, `2 → 0 : 10`) satisfies `IsInOneMACBC` (hence `IsOneMACBC`) with cut-edge `0 → 1` (`isInOneMACBC_counterexample₂`, `isOneMACBC_counterexample₂`).
  - With $\lambda_1 = \lambda_2 = 1$, `1 • oneMACBCCounterexample₁ + 1 • oneMACBCCounterexample₂` has `bw 0 2 = 10` and `bw 2 1 = 10`, and `maxComputationRate_counterexampleSum_eq_twelve` proves $R^*(N_1 + N_2) = 12 \neq 2$ (`maxComputationRate_counterexampleSum_ne_two`).
- **Formalized statement**: Require all $U$ networks to share a common cut `(S, Sᶜ)` crossed uniquely by `i^* → j^*` (`IsCutSetOneMACBC`, proved in `sum_cutSetOneMACBC_rate` and `sum_cutSetOneMACBC_real_rate`), or share the same cut-edge orientation (`IsOutOneMACBC` in `sum_outOneMACBC_rate` / `sum_outOneMACBC_real_rate`, or `IsInOneMACBC` in `sum_inOneMACBC_rate` / `sum_inOneMACBC_real_rate`).

### 3. Uniform Ring Network at $K = 2$ (Section 3.4.2, Theorem 5)

- **Source location**: `main.tex`, Section 3.4.2 (*Cycles and Rings*), Theorem 5 (lines 691–726).
- **Source statement**: The uniform ring network $\mathcal{N}_r(\vec{\beta}_r)$ is defined by $\beta_{12} = \beta_{23} = \cdots = \beta_{K1} = 1$, $\beta_{21} = \beta_{32} = \cdots = \beta_{1K} = 1$, and all other $\beta_{ij} = 0$, and Theorem 5 states $\frac{K}{K - 1} \le R^* \le 2$, proved by decomposing $\mathcal{N}_r$ into one clockwise uniform cycle and one counter-clockwise uniform cycle.
- **Note**: For $K \ge 3$, the clockwise and counter-clockwise uniform cycles are edge-disjoint and sum to the $\{0,1\}$-valued ring network (`summedRingNetwork_eq_uniformRingNetwork`). At $K = 2$, however, both cycles traverse the same two directed edges `(0, 1)` and `(1, 0)`: the entrywise $\{0,1\}$ network `uniformRingNetwork 2` has link bandwidth $1$ in each direction (and thus cut-set capacity $1$), whereas the superposition of the two directed $2$-cycles (`summedRingNetwork 2`) has link bandwidth $2$ in each direction.
- **Counterexample**: [`uniformRingNetwork_two_rate_eq_one`](Papers/arxiv_2602_22482/Topologies.lean) and [`uniformRingNetwork_two_counterexample`](Papers/arxiv_2602_22482/Topologies.lean) prove that for `K = 2` and any finite field `F`, `maxComputationRate (uniformRingNetwork 2 _) F = 1 < 2 = 2 / (2 - 1)`.
- **Formalized statement**:
  - For the entrywise $\{0,1\}$ uniform ring network `uniformRingNetwork K`, the bounds $\frac{K}{K-1} \le R^* \le 2$ hold for all $K \ge 3$ (`uniformRingNetwork_rate_bounds`).
  - For the multigraph superposition of the clockwise and counter-clockwise cycles `summedRingNetwork K`, the bounds $\frac{K}{K-1} \le R^* \le 2$ hold for all $K \ge 2$ (`summedRingNetwork_rate_bounds`).

## Source & Attribution

- **Title**: *On the Computation Rate of All-Reduce*
- **Author(s)**: Yufeng Zhou, Hua Sun
- **Copyright**: Copyright © 2026 Yufeng Zhou, Hua Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22482 (`arXiv:2602.22482v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2602.22482v1` (*On the Computation Rate of All-Reduce* by Yufeng Zhou and Hua Sun), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or open conjecture assumptions.

The formalization models one-hop noiseless integer-bandwidth communication networks `Network V` on finite vertex sets `V` with $K = |V| \ge 2$, causal zero-error All-Reduce protocols `AllReduceProtocol N F L n` over arbitrary finite fields $\mathbb{F}_q$ (`[Field F] [Finite F]`), the maximum computation rate $R^* = \sup L/N$ (`maxComputationRate`), the cut-set upper bound $\overline{R}$ (`cutSetBound`), and the Reduce-and-Broadcast linear programming lower bound $\underline{R}$ (`lpLowerBound`).

Every compiled definition, lemma, theorem, corollary, and worked example in `arXiv:2602.22482v1` is formalized. Three statement-level discrepancies discovered during formalization (regarding Footnote 2's out-degree condition for rooted MAC trees, Theorem 3's unoriented cut-edge combination assumption, and Theorem 5's entrywise $\{0,1\}$ uniform ring bound at $K = 2$) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

All declarations live in `namespace Papers.arxiv_2602_22482` across the seven concrete modules under [`Papers/arxiv_2602_22482/`](Papers/arxiv_2602_22482/):

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2602_22482/Model.lean) | Section 2 (*System Model*), Eqs. (2)–(5), Section 3.1 (`cutSetBound`) | `Network`, `cutCapacity`, `cutSetBound`, `tx`, `AllReduceProtocol`, `achievableRates`, `maxComputationRate`, `cutSetDeterminism`, `AllReduceProtocol.mono`, `AllReduceProtocol.parallel`, `AllReduceProtocol.timeExpand` |
| [`CutSetBound.lean`](Papers/arxiv_2602_22482/CutSetBound.lean) | Section 3.1 (*Cut-Set Upper Bound*), Eqs. (6)–(14), Theorem 1 | `entropic_cutCapacity_bound`, `entropic_cutSet_bound`, `protocol_cutSet_bound`, `bddAbove_achievableRates`, `maxComputationRate_le_cutSetBound` |
| [`TreesAndLP.lean`](Papers/arxiv_2602_22482/TreesAndLP.lean) | Section 3.2, Definitions 1–3, Footnote 2, Cayley counts, LP (16), Corollary 2.1, Eq. (17) | `RootedMACTree`, `RootedBCTree`, `RootedMACBC`, `card_rootedMACTree`, `card_rootedBCTree`, `card_rootedMACBC`, `IsLPFeasible`, `lpLowerBound`, `lpLowerBound_le_totalBw_div`, `lpLowerBound_eq_of_tight`, `cyclicOutDegCounterexample` |
| [`PipelinedAchievability.lean`](Papers/arxiv_2602_22482/PipelinedAchievability.lean) | Section 3.2, pipelined Reduce-and-Broadcast scheme, Theorem 2 | `pipelinedMACBCProtocol`, `rootedMACBC_rate_achievable`, `one_le_maxComputationRate_rootedMACBC`, `AllReduceProtocol.replicate`, `AllReduceProtocol.sumFamily`, `lpObjective_le_maxComputationRate`, `lpLowerBound_le_maxComputationRate` |
| [`OneMACBC.lean`](Papers/arxiv_2602_22482/OneMACBC.lean) | Section 3.3, Definition 4, Theorem 3, Fig. 4, Fig. 6 | `IsOutCutEdge`, `IsInCutEdge`, `IsCutEdge`, `exists_isCutEdge`, `rootedMACBC_rate_eq_one`, `IsOneMACBC`, `IsOutOneMACBC`, `IsInOneMACBC`, `IsCutSetOneMACBC`, `oneMACBC_rate_eq_one`, `sum_cutSetOneMACBC_rate`, `sum_cutSetOneMACBC_real_rate`, `sum_outOneMACBC_rate`, `sum_inOneMACBC_rate`, `sum_outOneMACBC_real_rate`, `sum_inOneMACBC_real_rate`, `oneMACBCCounterexample₁`, `oneMACBCCounterexample₂`, `two_lt_maxComputationRate_counterexampleSum`, `IsBidirectedTreeNetwork`, `bidirectedTree_rate_eq_minBw`, `fig4aNetwork`, `fig4bNetwork`, `fig4dNetwork`, `fig6TreeNetwork` |
| [`Topologies.lean`](Papers/arxiv_2602_22482/Topologies.lean) | Section 3.4.1 (Theorem 4, Fig. 7), Section 3.4.2 (Theorem 5, Fig. 8, Theorem 6) | `uniformCompleteNetwork_rate_bounds`, `uniformCycleNetwork_rate_bounds`, `summedRingNetwork_rate_bounds`, `uniformRingNetwork_rate_bounds`, `uniformRingNetwork_two_counterexample`, `threeCycleNetwork_rate_eq_of_le`, `threeCycleNetwork_rate_bounds_of_gt` |
| [`Hypercube.lean`](Papers/arxiv_2602_22482/Hypercube.lean) | Section 3.4.3 (Theorem 7, Example 1, Figs. 9–10) | `flipBit`, `uniformHypercubeNetwork`, `hypercubeMACBC`, `hypercubeMACBC_bw_flipBit`, `hypercubeMACBC_edge_count`, `hypercube_dim3_edge_count`, `lpLowerBound_uniformHypercubeNetwork`, `uniformHypercubeNetwork_rate_bounds` |

## Upstream Dependencies

- **Entropy and mutual information** (`PaperLib.InformationTheory.Entropy.Conditional`): Shannon entropy, conditional entropy, conditional mutual information, chain rules, subadditivity, and conditioning reductions used in [`CutSetBound.lean`](Papers/arxiv_2602_22482/CutSetBound.lean).
- **Cayley tree enumeration** (`PaperLib.Combinatorics.LabeledTree.Cayley` and `PaperLib.Combinatorics.LabeledTree.RootedForest`): bijection between parent maps reaching a root and undirected spanning trees, and Cayley's formula $K^{K-2}$ used in [`TreesAndLP.lean`](Papers/arxiv_2602_22482/TreesAndLP.lean).

## Verification

Verified on the checked-in commit with:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system`
- `lake exe axioms`
