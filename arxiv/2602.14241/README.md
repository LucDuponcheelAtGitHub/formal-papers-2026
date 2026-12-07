# Maximum $\sigma$-Irregularity of Trees with Given Order and Maximum Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Milan Bašić, *On the maximum $\sigma$-irregularity of trees with given order and maximum degree* (`arXiv:2602.14241v1`).

## Formalization Notes

This document records five mathematical discrepancies observed in Milan Bašić, *On the maximum $\sigma$-irregularity of trees with given order and maximum degree* (`main.tex`, `arXiv:2602.14241v1`), together with compiling Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2602_14241`.

## Source & Attribution

- **Title**: *On the maximum $\sigma$-irregularity of trees with given order and maximum degree*
- **Author**: Milan Bašić (University of Niš)
- **Source**: [arXiv:2602.14241](https://arxiv.org/abs/2602.14241) (`arXiv:2602.14241v1`, `main.tex`)
- **Copyright**: Copyright (c) 2026 Milan Bašić
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of warranties**: Provided as-is without warranties (see Section 5 of CC BY 4.0).
- **Adaptation notice**: AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-endorsement**: The original author does not endorse this adapted work.

## Scope

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2602.14241v1` (Sections 2–4, including Subsection 4.1) are formalized inside `namespace Papers.arxiv_2602_14241` and proved unconditionally with zero `sorry` placeholders.

Five minor mathematical discrepancies in `arXiv:2602.14241v1` identified during formalization are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

General graph-theoretic carriers and invariants (`SimpleGraph.edgeDegreePairCount`, `SimpleGraph.sigmaIndex`, `SimpleGraph.IsCaterpillar`, `SimpleGraph.doubleStar`, `SimpleGraph.pathGraph`, `SimpleGraph.starGraph`) are imported from `PaperLib` and `TauCeti`.

## Module & Source Correspondence

| Lean Module | Source (`main.tex`, `arXiv:2602.14241v1`) | Key Declarations (`Papers.arxiv_2602_14241`) |
|:--- |:--- |:--- |
| [LinearProgram.lean](Papers/arxiv_2602_14241/LinearProgram.lean) | Section 3 (`thm:SO-LP-1-Delta`, `eq:lambda`–`eq:Fij-explicit`, lines 371–747) | `sigmaDualLambda`, `sigmaDualMu`, `sigmaDualSlack`, `sigmaPairObjective`, `IsTreeEdgePairFeasible`, `optimalEdgePairLP`, `sigmaPairObjective_le_dual`, `optimalEdgePairLP_maximizes`, `optimalEdgePairLP_unique`, `optimalCounts_int_iff`, `exists_integral_optimalLP_not_mod_one`, `optimalVertexCounts_int_iff` |
| [Formulation.lean](Papers/arxiv_2602_14241/Formulation.lean) | Section 2 & Section 3 bridge (`def:sigma`, `eq:tree-sum-ni`–`eq:LP-constraint-w`, strict LP bound for $n \not\equiv 1 \pmod{\Delta}$, lines 239–375, 745–746) | `treeSigmaIndex_eq_sigmaPairObjective`, `tree_sum_degreeCount_eq_card`, `tree_sum_mul_degreeCount_eq_two_mul_card_sub_two`, `tree_edgeDegreePairCount_split_eq_mul_degreeCount`, `isTreeEdgePairFeasible_of_isTree`, `sigmaIndex_eq_dual_sub_penalty_of_isTree`, `sigmaIndex_le_dual_of_isTree`, `sigmaIndex_eq_dual_iff_of_isTree`, `sigmaIndex_eq_optimalEdgePairLP_iff_of_isTree`, `sigmaIndex_lt_dual_of_not_modEq_one` |
| [SlackBounds.lean](Papers/arxiv_2602_14241/SlackBounds.lean) | Section 4 (`lem:optimal-pair-F`, `lem:iF-i2-dominates-DD`, `lem:Delta-1FiDelta`, `lem:Fpq-lower-by-F3D`, lines 792–1092, 1154–1223) | `lem_optimal_pair_F_case1_strict_lt_Icc`, `optimal_pair_slack_case1_not_attained_below_delta`, `sigmaDualSlack_le_of_le_half_plus_three`, `sigmaDualSlack_two_le_of_half_plus_four_le`, `sigmaDualSlack_self_lt_mul_two`, `sigmaDualSlack_three_delta_le_delta`, `sigmaDualSlack_self_lt_pred_mul_delta`, `sigmaDualSlack_three_delta_le_of_le_half_plus_three`, `sigmaDualSlack_self_lt_one_two`, `sigmaDualSlack_self_lt_two_two` |
| [PenaltyMinimization.lean](Papers/arxiv_2602_14241/PenaltyMinimization.lean) | Section 4 (`def:P(T)`, `lem:block-without-Delta`, `thm:Pmin-n0modDelta`, lines 768–781, 1094–1148, 1240–1396) | `treePenalty`, `sigmaIndex_eq_dual_sub_treePenalty`, `treePenalty_pos_of_not_modEq_one`, `lem_block_without_Delta`, `blockWithoutDeltaWitness`, `treePenalty_ge_sigmaDualSlack_self`, `treePenalty_eq_sigmaDualSlack_self_iff`, `doubleStar_treePenalty_eq_sigmaDualSlack_self`, `sigmaIndex_le_dual_sub_slack_of_dvd`, `sigmaIndex_eq_dual_sub_slack_iff_of_dvd` |
| [TtOneOpt.lean](Papers/arxiv_2602_14241/TtOneOpt.lean) | Subsection 4.1 (`lem:TT1opt` forward part and $n = \Delta k + 1$ bound, lines 1416–1452) | `TtOneOptVert`, `ttOneOpt`, `card_ttOneOpt`, `isTree_ttOneOpt`, `maxDegree_ttOneOpt`, `treePenalty_ttOneOpt`, `sigmaIndex_ttOneOpt`, `isCaterpillar_ttOneOpt`, `treePenalty_eq_zero_iff_support`, `treePenalty_eq_zero_degree_structure`, `sigmaIndex_le_ttOneOpt_of_card_eq`, `sigmaIndex_eq_ttOneOpt_iff_treePenalty_eq_zero` |
| [ExtremalOneMod.lean](Papers/arxiv_2602_14241/ExtremalOneMod.lean) | Subsection 4.1 (`lem:TT1opt` converse characterization and uniqueness, lines 1431–1507) | `treePenalty_eq_zero_and_isCaterpillar_iff`, `treePenalty_eq_zero_iff_iso_of_le_three`, `ttOneOptCounterexample`, `isTree_ttOneOptCounterexample`, `ttOneOptCounterexample_props`, `not_isCaterpillar_ttOneOptCounterexample`, `isEmpty_ttOneOptCounterexample_iso`, `sigmaIndex_eq_ttOneOpt_iff_iso_of_isCaterpillar`, `sigmaIndex_eq_ttOneOpt_iff_iso_of_le_three` |
| [ExtremalZeroMod.lean](Papers/arxiv_2602_14241/ExtremalZeroMod.lean) | Subsection 4.1 (`lem:TT0opt` forward evaluation, $n = \Delta(k + 1)$ bound, and boundary/non-caterpillar witnesses, lines 1512–1590) | `subdivideEdgeAttachLeaves`, `TtZeroOptPaperVert`, `ttZeroOptPaper`, `card_ttZeroOptPaper`, `isTree_ttZeroOptPaper`, `maxDegree_ttZeroOptPaper`, `treePenalty_ttZeroOptPaper`, `sigmaIndex_ttZeroOptPaper`, `sigmaIndex_le_zeroMod_bound_of_card_eq`, `sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq`, `isEmpty_ttZeroOptPaper_index_one`, `doubleStar_sigmaIndex_eq_zeroMod_bound`, `ttZeroOptPendantSubdivExample`, `isEmpty_ttZeroOptPendantSubdivExample_iso` |
| [ExtremalZeroModConverse.lean](Papers/arxiv_2602_14241/ExtremalZeroModConverse.lean) | Subsection 4.1 (`lem:TT0opt` converse characterizations: $k = 1$ double-star, $k = 2$ unrestricted, $k \ge 2$ caterpillars, lines 1518–1583) | `isCaterpillar_ttZeroOptPaper`, `treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar`, `sigmaIndex_eq_zeroMod_bound_iff_iso_doubleStar`, `treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff`, `sigmaIndex_eq_zeroMod_bound_iff_exists_iso_of_isCaterpillar`, `treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two`, `sigmaIndex_eq_ttZeroOptPaper_iff_iso_of_eq_two`, `not_isCaterpillar_ttZeroOptPendantSubdivExample` |

## 1. Section 3 (Remark after Theorem 3.2, lines 742–743): Integrality of Optimal Edge-Pair Counts

- **Source statement (`arXiv:2602.14241v1`, lines 742–743)**:
  > *"The expressions for $m_{1,\Delta}$ and $m_{2,\Delta}$ are integral if and only if $n \equiv 1 \pmod{\Delta}$."*
- **Note**: In the optimal LP solution $m_{1,\Delta} = \frac{(\Delta - 2)n + \Delta + 2}{\Delta}$ and $m_{2,\Delta} = \frac{2(n - \Delta - 1)}{\Delta}$, both quantities are integers if and only if $\Delta \mid 2(n - 1)$ (i.e., $n \equiv 1 \pmod{\Delta}$ when $\Delta$ is odd, and $n \equiv 1 \pmod{\Delta/2}$ when $\Delta$ is even). By contrast, the associated vertex-count expression $n_2 = \frac{n - \Delta - 1}{\Delta}$ is integral if and only if $n \equiv 1 \pmod{\Delta}$.
- **Lean counterexample**: `exists_integral_optimalLP_not_mod_one` in [LinearProgram.lean](Papers/arxiv_2602_14241/LinearProgram.lean) ($\Delta = 4$, $n = 7$, where $m_{1,4} = 5$, $m_{2,4} = 1$, and $m_{1,4} + m_{2,4} = 6 = n - 1$, yet $7 \not\equiv 1 \pmod{4}$).
- **Amended theorems**: `optimalCounts_int_iff` ($\Delta \mid 2(n - 1)$ for the optimal edge-pair counts) and `optimalVertexCounts_int_iff` ($n \equiv 1 \pmod{\Delta}$ for the vertex counts) in [LinearProgram.lean](Papers/arxiv_2602_14241/LinearProgram.lean).

## 2. Section 4 (Lemma 4.1, lines 798–801): Upper Endpoint of $j$

- **Source statement (`arXiv:2602.14241v1`, lines 798–801)**:
  Item 1 states that for every $3 \le i \le \lfloor(\Delta + 3)/2\rfloor$, the function $j \mapsto F(i, j)$, $1 \le j \le \Delta - 1$, attains its minimum at $j = \Delta$. Item 2 similarly prints $1 \le j \le \Delta - 1$ while its proof and application in Theorem 4.6 use $1 \le j \le \Delta$.
- **Note**: In Item 1, the printed interval $1 \le j \le \Delta - 1$ excludes $j = \Delta$, and in fact $F(i, \Delta) < F(i, j)$ holds strictly for every $1 \le j \le \Delta - 1$. For instance, at $\Delta = 4$ and $i = 3$ ($\lambda = 10$, $\mu = -7/2$), one has $F(3, 4) = 4/3 < 19/6 = F(3, 3) < 23/6 = F(3, 2) < 35/6 = F(3, 1)$, so $j = \Delta = 4$ lies strictly outside $\{1, 2, 3\}$ and attains a strictly smaller value than every $j \in \{1, 2, 3\}$. The intended domain of $j$ in both items is $1 \le j \le \Delta$.
- **Lean counterexample**: `lem_optimal_pair_F_case1_strict_lt_Icc` and `optimal_pair_slack_case1_not_attained_below_delta` in [SlackBounds.lean](Papers/arxiv_2602_14241/SlackBounds.lean) (proving $4 \notin \{1, 2, 3\}$ and `sigmaDualSlack 4 3 4 < sigmaDualSlack 4 3 j` for all $j \in \{1, 2, 3\}$).
- **Amended theorems**: `sigmaDualSlack_le_of_le_half_plus_three` (Item 1 on $1 \le j \le \Delta$) and `sigmaDualSlack_two_le_of_half_plus_four_le` (Item 2 on $1 \le j \le \Delta$) in [SlackBounds.lean](Papers/arxiv_2602_14241/SlackBounds.lean).

## 3. Section 4 (Lemma 4.4, line 1104): Scope of the Vanishing Hypothesis $n_{i'} = 0$

- **Source statement (`arXiv:2602.14241v1`, lines 1103–1109)**:
  With $t := \lfloor(\Delta + 3)/2\rfloor$, Lemma 4.4 assumes $\Delta \mid n$, $n_{i'} = 0$ for all $i' > t$, and $m_{\Delta,\Delta} = 0$, and concludes $E_{\le t} \ge \Delta - 1$.
- **Note**: For $\Delta \ge 4$ one has $t < \Delta$, so requiring $n_{i'} = 0$ for all $i' > t$ forces $n_\Delta = 0$, contradicting the standing hypothesis that $T$ has maximum degree $\Delta$ (which implies $n_\Delta \ge 1$). In the proof (lines 1118–1135) and in its application in Theorem 4.6, $\Delta$-vertices are present ($x = \Delta n_\Delta$) and the vanishing hypothesis is intended for intermediate degrees $t < i' < \Delta$.
- **Lean contradiction, witness, & amended theorem**: `not_forall_gt_half_degreeCount_eq_zero` (proving the literal hypothesis contradicts $T.\mathrm{maxDegree} = \Delta \ge 4$), `blockWithoutDeltaWitness` (`isTree_blockWithoutDeltaWitness`, `blockWithoutDeltaWitness_props`: an 8-vertex tree with $\Delta = 4$, $t = 3$, $n_4 = 1$, $n_3 = 1$, $n_2 = 1$, $n_1 = 5$, and $E_{\le 3} = 3 = \Delta - 1$), and `lem_block_without_Delta` (assuming `∀ i', (Δ + 3) / 2 < i' → i' < Δ → T.degreeCount i' = 0`) in [PenaltyMinimization.lean](Papers/arxiv_2602_14241/PenaltyMinimization.lean).

## 4. Section 4 (Theorem 4.6, lines 1251–1252): Strict Positivity $m_{2,\Delta} > 0$ at $n = 2\Delta$

- **Source statement (`arXiv:2602.14241v1`, lines 1248–1264)**:
  For $\Delta \ge 4$ and $\Delta \mid n$, Theorem 4.6 asserts that $P(T) = F(\Delta, \Delta)$ holds if and only if $m_{\Delta,\Delta} = 1$, $m_{1,\Delta} > 0$, $m_{2,\Delta} > 0$, and $m_{i,j} = 0$ for all other $(i, j)$, with $n_2 = n/\Delta - 2$ and $m_{2,\Delta} = 2n_2$.
- **Note**: When $n = 2\Delta$, the parameter formulas give $n_2 = 0$ and $m_{2,\Delta} = 0$, contradicting $m_{2,\Delta} > 0$. The balanced double star $S_{\Delta-1, \Delta-1}$ of order $2\Delta$ has maximum degree $\Delta$, edge multiplicities $m_{\Delta,\Delta} = 1$, $m_{1,\Delta} = 2\Delta - 2$, $m_{2,\Delta} = 0$, and attains $P(T) = F(\Delta, \Delta)$.
- **Lean counterexample**: `doubleStar_treePenalty_eq_sigmaDualSlack_self` and `exists_treePenalty_eq_and_edgeDegreePairCount_two_max_eq_zero` on `doubleStar (Δ - 1) (Δ - 1)` in [PenaltyMinimization.lean](Papers/arxiv_2602_14241/PenaltyMinimization.lean).
- **Amended theorems**: `treePenalty_eq_sigmaDualSlack_self_iff` (characterizing $P(T) = F(\Delta, \Delta)$ via $m_{\Delta,\Delta} = 1$ and $m_{i,j} = 0$ outside $\{(1,\Delta), (2,\Delta), (\Delta,\Delta)\}$) and `edgeDegreePairCount_two_max_pos_iff_of_treePenalty_eq` ($m_{2,\Delta} > 0 \iff 3\Delta \le n$) in [PenaltyMinimization.lean](Papers/arxiv_2602_14241/PenaltyMinimization.lean).

## 5. Subsection 4.1 (Lemmas 4.7 and 4.8, lines 1431–1432 and 1515–1525): Converse Characterizations of Extremal Trees

- **Source statements (`arXiv:2602.14241v1`, lines 1431–1432 and 1515–1525)**:
  1. Lemma 4.7 states that for $k \ge 1$ and $n = \Delta k + 1$, a tree $T$ of order $n$ and maximum degree $\Delta \ge 4$ satisfies $P(T) = 0$ if and only if $T \cong TT^1_{\mathrm{opt}}(k)$.
  2. Lemma 4.8 states that for $k \ge 1$ and $n = \Delta k + \Delta$, a tree $T$ of order $n$ and maximum degree $\Delta \ge 4$ satisfies $P(T) = F(\Delta, \Delta)$ if and only if $T \in TT^0_{\mathrm{opt}}(k)$, defined by subdividing a spine edge $v_i v_{i+1}$ of $TT^1_{\mathrm{opt}}(k)$ with odd $3 \le i \le 2k - 1$ and attaching $\Delta - 2$ pendant leaves.
- **Note**:
  1. In Lemma 4.7, the induction reconstruction (lines 1502–1504) is unique when $T$ is a caterpillar (whose non-leaf subtree is a path) or when $1 \le k \le 3$, because at most two degree-$\Delta$ vertices can be separated by degree-2 connectors without branching. For $k \ge 4$, a degree-$\Delta$ vertex can join three or more degree-2 connectors: at $k = 4, \Delta = 4, n = 17$, joining a central degree-4 vertex (with 1 leaf) via three degree-2 vertices to three outer degree-4 vertices (each with 3 leaves) gives a 17-vertex tree with $P(T) = 0$ that is not a caterpillar and not isomorphic to $TT^1_{\mathrm{opt}}(4)$.
  2. In Lemma 4.8, at $k = 1$ ($n = 2\Delta$), the defining range $3 \le i \le 2k - 1$ is empty while the balanced double star $S_{\Delta-1, \Delta-1}$ is the unique extremal tree attaining $P(T) = F(\Delta, \Delta)$. At $k = 2$ ($n = 3\Delta$), every extremal tree is automatically a caterpillar and is uniquely isomorphic to the single member of $TT^0_{\mathrm{opt}}(2)$. For $k \ge 3$, subdividing a pendant $(1, \Delta)$ edge of $TT^1_{\mathrm{opt}}(k)$ and attaching $\Delta - 2$ leaves yields a non-caterpillar tree with $P(T) = F(\Delta, \Delta)$ outside $TT^0_{\mathrm{opt}}(k)$ (for example, at $k = 3, \Delta = 4, n = 16$, leaving a degree-4 vertex with 1 leaf neighbor, 2 degree-2 neighbors, and 1 degree-4 neighbor). Restricted to caterpillars, the converse holds for all $k \ge 2$.
- **Lean counterexamples**:
  - `ttOneOptCounterexample` (`ttOneOptCounterexample_props`, `not_isCaterpillar_ttOneOptCounterexample`, `isEmpty_ttOneOptCounterexample_iso`) in [ExtremalOneMod.lean](Papers/arxiv_2602_14241/ExtremalOneMod.lean).
  - `isEmpty_ttZeroOptPaper_index_one`, `doubleStar_sigmaIndex_eq_zeroMod_bound`, and `ttZeroOptPendantSubdivExample` (`ttZeroOptPendantSubdivExample_props`, `isEmpty_ttZeroOptPendantSubdivExample_iso`) in [ExtremalZeroMod.lean](Papers/arxiv_2602_14241/ExtremalZeroMod.lean), plus `not_isCaterpillar_ttZeroOptPendantSubdivExample` in [ExtremalZeroModConverse.lean](Papers/arxiv_2602_14241/ExtremalZeroModConverse.lean).
- **Amended theorems**:
  - `treePenalty_eq_zero_and_isCaterpillar_iff`, `treePenalty_eq_zero_iff_iso_of_le_three`, `sigmaIndex_eq_ttOneOpt_iff_iso_of_isCaterpillar`, and `sigmaIndex_eq_ttOneOpt_iff_iso_of_le_three` in [ExtremalOneMod.lean](Papers/arxiv_2602_14241/ExtremalOneMod.lean).
  - `sigmaIndex_le_zeroMod_bound_of_card_eq`, `sigmaIndex_eq_zeroMod_bound_iff_treePenalty_eq`, `sigmaIndex_le_ttZeroOptPaper_of_card_eq`, and `sigmaIndex_eq_ttZeroOptPaper_iff_treePenalty_eq` in [ExtremalZeroMod.lean](Papers/arxiv_2602_14241/ExtremalZeroMod.lean).
  - `isCaterpillar_ttZeroOptPaper`, `treePenalty_eq_sigmaDualSlack_self_iff_iso_doubleStar`, `sigmaIndex_eq_zeroMod_bound_iff_iso_doubleStar`, `treePenalty_eq_sigmaDualSlack_self_and_isCaterpillar_iff`, `sigmaIndex_eq_zeroMod_bound_iff_exists_iso_of_isCaterpillar`, `treePenalty_eq_sigmaDualSlack_self_iff_iso_of_eq_two`, and `sigmaIndex_eq_ttZeroOptPaper_iff_iso_of_eq_two` in [ExtremalZeroModConverse.lean](Papers/arxiv_2602_14241/ExtremalZeroModConverse.lean).
