# Formalization of *On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled text of `RamseyUnbalancedTrees.tex` (`arXiv:2606.11410`, *On Balance, To What Degree is Burr's Conjecture True?*, Shagnik Das, Bruce Reed, Jozef Skokan).

### 1. Lower bound on $t_1$ in `Theorem \ref{maintheorem1}`, part (ii) (`line 101`)

- **Source statement**: `Theorem \ref{maintheorem1}` (`line 101`) asserts that *"given any $t_2 \ge 2t_1$, there is a $(t_1, t_2)$-tree $T$ with $\Delta(T) \le t_2 - t_1 + \tilde{O}(t_2^{2/3})$ and $\mathcal{R}(T) \ge 2t_2 + \Omega(\log t_2)$."*
- **Note**: As stated, the theorem omits the hypothesis $t_1 \ge 40 t_2^{2/3} \log^{1/3} t_2$ present in `Proposition \ref{prop:bounded-degree-lower-bound}` (`lines 117–119`, which enforces $40 t_2^{2/3} \log^{1/3} t_2 \le x \le t_1$). When $t_1 = 1$, every $(1, t_2)$-tree $T$ is a star $K_{1, t_2}$, whose diagonal Ramsey number is at most $2t_2$ for every $t_2 \ge 2$ (including arbitrarily large $t_2 \ge 10^6$), so $2t_2 + c \log t_2 \le \mathcal{R}(T)$ fails for every $c > 0$. (Compare also the explicit $t_1 = O(1)$ caveat on `line 85` preceding `Theorem \ref{maintheorem}`.)
- **Compiling counterexample**:
  - `Papers.arxiv_2606_11410.errata_unbalanced_star_ramsey_le`: proves `edgeRamseyNumber₂ T T ≤ 2 * t₂` for every finite `(1, t₂)`-tree `T`.
  - `Papers.arxiv_2606_11410.errata_maintheorem1_part2_t1_one_counterexample`: proves `¬ (2 * t₂ + c * Real.log t₂ ≤ edgeRamseyNumber₂ T T)` for any `2 ≤ t₂`, `0 < c`, and `(1, t₂)`-tree `T`.
- **Formalization**: `Papers.arxiv_2606_11410.maintheorem1_part2` and `Papers.arxiv_2606_11410.maintheorem1` formalize part (ii) under the sharp hypotheses `10 ^ 6 ≤ t₂`, `2 * t₁ ≤ t₂`, and `40 * t₂ ^ (2 / 3) * (Real.log t₂) ^ (1 / 3) ≤ t₁`.

### 2. Boundary cases for $\Delta(T(\ell, m, k, s))$ and part ordering (`line 140`)

- **Source statement**: Following `Definition \ref{dfn:trees}` ($\ell \ge m \ge 0$, $k \ge 0$, $s \ge 0$), `line 140` states that *"observe that $T(\ell, m, k, s)$ is an $(mk + 2, \ell + s + 1)$-tree whose maximum degree is $\max(\ell + 1, s + 1, k + 1, 2)$."*
- **Note**:
  1. When $m = 0$ or $k = 0$, no neighbor of $r_1$ receives $k$ extra leaves, so no vertex of $T(\ell, m, k, s)$ has degree $k + 1$; the formula $\max(\ell + 1, s + 1, k + 1, 2)$ fails whenever $k + 1 > \max(\ell + 1, s + 1, 2)$.
  2. Under the paper's $|I_1| \le |I_2|$ convention (`line 66`), calling $T(\ell, m, k, s)$ an $(mk + 2, \ell + s + 1)$-tree also requires $mk + 2 \le \ell + s + 1$.
- **Compiling counterexample**:
  - `Papers.arxiv_2606_11410.errata_doubleStarPathTree_maxDegree_counterexample`: shows that `(ℓ, m, k, s) = (1, 0, 3, 0)` satisfies `m ≤ ℓ` and `m * k + 2 ≤ ℓ + s + 1` (`IsUnbalancedTree (doubleStarPathTree 1 0 3 0) 2 2`), yet `(doubleStarPathTree 1 0 3 0).maxDegree = 2 ≠ 4 = max (max (1 + 1) (0 + 1)) (max (3 + 1) 2)`.
  - `Papers.arxiv_2606_11410.errata_doubleStarPathTree_part_order_counterexample`: shows that `(1, 1, 3, 0)` satisfies `m ≤ ℓ` yet `m * k + 2 = 5 > 2 = ℓ + s + 1`.
- **Formalization**:
  - `Papers.arxiv_2606_11410.maxDegree_doubleStarPathTree`: exact equality `max (max (ℓ + 1) (s + 1)) (max (k + 1) 2)` when `1 ≤ m` and `m ≤ ℓ`.
  - `Papers.arxiv_2606_11410.maxDegree_doubleStarPathTree_of_zero`: exact equality `max (max (ℓ + 1) (s + 1)) 2` when `m = 0 ∨ k = 0`.
  - `Papers.arxiv_2606_11410.isUnbalancedTree_doubleStarPathTree`: states `(m * k + 2, ℓ + s + 1)` under `m ≤ ℓ` and `m * k + 2 ≤ ℓ + s + 1`.

### 3. Bound $n \le 2.01 t_2$ for `Proposition \ref{mainlem}` when $1 \le t_1 \le 15$ (`line 249`)

- **Source statement**: After `Proposition \ref{mainlem}` ($t_2 \ge 500 t_1$, $n = 2t_2 + \max(5 t_1^2 / (2 t_2), 20 \sqrt{t_1})$) and `Proposition \ref{mainlem3}`, `line 249` states that *"the given number of vertices then satisfies $n \le 2.01 t_2$."*
- **Note**: For $1 \le t_1 \le 15$ and $500 t_1 \le t_2 < 2000 \sqrt{t_1}$, we have $20 \sqrt{t_1} > 0.01 t_2$, so $n > 2.01 t_2$.
- **Compiling counterexample**: `Papers.arxiv_2606_11410.errata_mainlem_threshold_counterexample` verifies that `(t₁, t₂) = (1, 500)` satisfies `500 * t₁ ≤ t₂`, while `2 * t₂ + max (5 * t₁ ^ 2 / (2 * t₂)) (20 * √t₁) = 1020 > 1005 = 2.01 * 500`.
- **Formalization**:
  - `Papers.arxiv_2606_11410.mainlem_threshold_le_two_point_zero_one_mul`: proves `2 * t₂ + max (5 * t₁ ^ 2 / (2 * t₂)) (20 * √t₁) ≤ 2.01 * t₂` whenever `16 ≤ t₁` and `500 * t₁ ≤ t₂`.
  - `Papers.arxiv_2606_11410.five_mul_le_floor_two_point_zero_one_mul` and `prop_mainlem`: when `1 ≤ t₁ ≤ 15`, restricting `G` to `min n ⌊2.01 * t₂⌋₊` vertices satisfies both `2 * t₂ + 5 * t₁ ≤ n' ≤ 2.01 * t₂` and reduces `prop_mainlem` to `exists_copy_of_approxExtremalPartition_large_D`.

### 4. Strictness in the non-centered leaf-pair inequality (`line 310`)

- **Source statement**: For a non-centered $(t_1, t_2)$-tree with $t_2 \ge 500 t_1$ and $I_1 = \{s_1, \dots, s_{t_1}\}$ ordered in decreasing order of leaf-child count $\ell_i$, `line 310` states that for any $S \subseteq I_1$ meeting every pair $\{(s_{2i-1}, s_{2i}) : 2i \le |I_1|\}$, $\sum_{j : s_j \in S} \ell_j > \tfrac{1}{2}(|L_2| - \ell_1) > \tfrac{t_2}{3}$.
- **Note**: When $t_1$ is odd, all $\ell_i$ are equal, and $S$ selects only $\{s_2, s_4, \dots, s_{t_1 - 1}\}$, equality holds: $\sum_{j : s_j \in S} \ell_j = \tfrac{1}{2}(|L_2| - \ell_1)$.
- **Compiling counterexample**: `Papers.arxiv_2606_11410.balancedFiveBridgeCaterpillar` and `Papers.arxiv_2606_11410.errata_noncenter_leaf_pair_equality_counterexample` construct a $(5, 2504)$-caterpillar tree (`500 * 5 ≤ 2504`, no center) with $|L_2| = 2500$ and $\ell_i = 500$ for all $i$, where $S = \{s_2, s_4\}$ yields $\sum_{j \in S} \ell_j = 1000 = \tfrac{1}{2}(2500 - 500)$.
- **Formalization**: `Papers.arxiv_2606_11410.noncenter_leaf_pair_sum_gt` proves the non-strict inequality `(|L₂| - ℓ₁) / 2 ≤ ∑_{j ∈ S} ℓ_j` together with the strict bound `t₂ / 3 < ∑_{j ∈ S} ℓ_j`.

## Source & Attribution

- **Title**: *On Balance, To What Degree is Burr's Conjecture True?*
- **Author(s)**: Shagnik Das, Bruce Reed, Jozef Skokan
- **Copyright**: Copyright © 2026 Shagnik Das, Bruce Reed, Jozef Skokan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.11410 (`arXiv:2606.11410v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves all definitions, constructions, intermediate lemmas, propositions, and main theorems of `RamseyUnbalancedTrees.tex` (`arXiv:2606.11410`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

Four minor statement discrepancies in the compiled source preprint (concerning the omitted lower bound on $t_1$ in Theorem `maintheorem1` part (ii), boundary degree/order conditions on $T(\ell, m, k, s)$, the $1 \le t_1 \le 15$ regime in the $n \le 2.01 t_2$ remark, and equality in the non-centered leaf-pair inequality) are documented with compiling Lean counterexamples and proved adjusted formulations in `## Formalization Notes`.

All declarations live inside `namespace Papers.arxiv_2606_11410` and build on canonical `SimpleGraph`, two-color `edgeRamseyNumber₂`, `IsTree`, bipartite Hall matching, and finite Hoeffding/Chernoff concentration carriers.

## Module Map

- [`Papers/arxiv_2606_11410.lean`](Papers/arxiv_2606_11410/): Root module exporting all paper modules.
- [`Defs.lean`](Papers/arxiv_2606_11410/Defs.lean): `(t₁, t₂)`-trees (`IsUnbalancedTree`), `unbalancedTreeRamseySup`, greedy peeling and bipartite embedding helpers, `unbalancedTree_upper_O`, `burr_lower_bound`, `leafAttachedStar`, `derangedStar`, and `doubleStarPathTree`.
- [`Colourings.lean`](Papers/arxiv_2606_11410/Colourings.lean): `(a, b; δ, Δ, γ)`-colourings (`IsAbcColouring`) and constructions (a), (b), and probabilistic construction (c) via multiplicative Chernoff bounds (`exists_abcColouring_{a,b,c}`).
- [`LowerBounds.lean`](Papers/arxiv_2606_11410/LowerBounds.lean): Red/blue avoidance (`no_red_*`, `no_blue_*`), `prop_main_lower_bound`, and `prop_bounded_degree_lower_bound`.
- [`TreeMachinery.lean`](Papers/arxiv_2606_11410/TreeMachinery.lean): Jordan centroid (`centroidRoot`), leaf set `treeLeavesInPart₂`, Hall extension (`exists_extend_tree_copy_of_hall`), high-degree cleaning (`exists_delete_high_degree_bounds`), `IsTreeCenter`, `noncenter_leaf_pair_sum_gt`, and `noncenter_component_partition`.
- [`CommonBipartite.lean`](Papers/arxiv_2606_11410/CommonBipartite.lean): `IsApproxExtremalPartition`, bipartite `k`-core extraction, cross-edge deletion helpers, and centered embedding splits.
- [`CommonLemmaNoncenterClaim.lean`](Papers/arxiv_2606_11410/CommonLemmaNoncenterClaim.lean), [`CommonLemmaNoncenter.lean`](Papers/arxiv_2606_11410/CommonLemmaNoncenter.lean): Case 2 (non-centered) of `commonlem` (`exists_isApproxExtremalPartition_of_no_center`).
- [`CommonLemmaCenterBranch.lean`](Papers/arxiv_2606_11410/CommonLemmaCenterBranch.lean), [`CommonLemmaCenterDense.lean`](Papers/arxiv_2606_11410/CommonLemmaCenterDense.lean), [`CommonLemmaCenter.lean`](Papers/arxiv_2606_11410/CommonLemmaCenter.lean): Case 1 (centered) of `commonlem` (`exists_isApproxExtremalPartition_of_center`).
- [`UpperBoundMainNoCenter.lean`](Papers/arxiv_2606_11410/UpperBoundMainNoCenter.lean), [`UpperBoundMainCenterAux.lean`](Papers/arxiv_2606_11410/UpperBoundMainCenterAux.lean), [`UpperBoundMain.lean`](Papers/arxiv_2606_11410/UpperBoundMain.lean): Proof of `prop_mainlem` (`Proposition \ref{mainlem}`) via adaptive non-centered Hall embedding and centered branch-embedding.
- [`UpperBoundBoundedDegAux.lean`](Papers/arxiv_2606_11410/UpperBoundBoundedDegAux.lean), [`UpperBoundBoundedDegCenter.lean`](Papers/arxiv_2606_11410/UpperBoundBoundedDegCenter.lean), [`UpperBoundBoundedDegNoCenter.lean`](Papers/arxiv_2606_11410/UpperBoundBoundedDegNoCenter.lean), [`UpperBoundBoundedDeg.lean`](Papers/arxiv_2606_11410/UpperBoundBoundedDeg.lean): Proof of `prop_mainlem3` (`Proposition \ref{mainlem3}`) including finite-trajectory Hoeffding concentration on light leaf-parents and Hall avoidance on heavy leaf-parents.
- [`MainTheorems.lean`](Papers/arxiv_2606_11410/MainTheorems.lean): Final assembly of `commonlem`, `prop_mainlem`, `prop_mainlem3`, `maintheorem`, `maintheorem1`, joint non-vacuity witness, and compiling counterexamples for `## Formalization Notes`.
