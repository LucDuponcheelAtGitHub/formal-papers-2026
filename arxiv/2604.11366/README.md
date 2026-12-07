# The Turán Number of the Cartesian Product of a Star and an Edge (`arXiv:2604.11366v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record intermediate claims that do not hold as stated encountered in the compiled LaTeX source (`main.tex`, `arXiv:2604.11366v1`), together with verified Lean 4 counterexamples and the adjusted formulations used in the formalization. All numbered theorems and lemmas in the paper (Theorems 1.1–1.5, 4.1–4.2, and Lemmas 2.1–2.3, 3.1, 4.1–4.2, 5.1) remain valid as stated.

### 1. Strict inequality in Equation (9) for $t \ge 3$

- **Location**: Section 2.3, proof of Lemma 2.2, Equation (9).
- **Compiled statement**: For a $B_t$-free bipartite graph $G = (V_1, V_2)$, the proof states the equality
  $$N_2(C_4, G) = \sum_{\substack{S \subseteq V_2,\, |S| = t \\ S \text{ is good}}} \binom{d(S)}{2} \binom{t}{2}.$$
- **Why equality fails for $t \ge 3$**: By definition, $N_2(C_4, G)$ counts every $4$-cycle $u_1 v_1 u_2 v_2$ whose $V_2$-pair $\{u_1, u_2\}$ is contained in *some* good $t$-subset $S \subseteq V_2$. When $t \ge 3$, $v_1$ and $v_2$ need not be common neighbors of all of $S$: they only need to be common neighbors of $\{u_1, u_2\}$. Thus the right-hand side counts only those good $4$-cycles whose $V_1$-pair lies in $N(S)$, giving a lower bound $\le N_2(C_4, G)$ rather than an equality (for $t = 2$, $\{u_1, u_2\} = S$ forces $\{v_1, v_2\} \subseteq N(S)$, so equality does hold).
- **Counterexample (`SpecialFourCycles.lean`)**: For $t = 3$ and every $n \ge 9$, let `bipNineGraph n` on $\mathrm{Fin}\, n$ have parts $X = \{0, 1, 2\}$ and $Y = \{3, \dots, n - 1\}$, with complete bipartite edges between $\{0, 1, 2\}$ and $\{3, 4, 5, 6\}$ ($K_{3, 4}$) plus edges between $\{0, 1\}$ and $\{7, 8\}$ ($K_{2, 2}$). It is bipartite (`isBipartiteWith_bipNineGraph`) and $B_3$-free (`free_bookCycleGraph_three_bipNineGraph`, as any connected bipartite copy of $B_3$ has $4$ vertices in each part whereas $|X| = 3$), yet satisfies the strict inequality `sum_goodSet_choose_two_lt_bipGoodFourCycleCount_bipNineGraph` (the right-hand sum equals $18$, while $N_X(C_4, G) = 27 > 18$).
- **Formalization**: Replace `=` with `≤` for general $t \ge 1$ (`sum_goodSet_choose_two_le_bipGoodFourCycleCount`), which is the exact direction needed to conclude Lemma 2.2 (`bipGoodFourCycleCount_ge`), and prove the exact equality for $t = 2$ (`bipGoodFourCycleCount_two_eq_sum`), which is the only case where equality is subsequently used (Section 5).

### 2. Same-side overcounting of good $4$-cycles in non-bipartite $B_t$-free graphs

- **Location**: Section 2.3, prose immediately preceding Lemma 2.3.
- **Compiled statement**: For a (not necessarily bipartite) $B_t$-free graph $G$, the text asserts that a fixed $4$-cycle $x_1 y_1 x_2 y_2$ cannot be counted twice from the same opposite pair $\{x_1, x_2\}$, arguing that if two distinct good $t$-sets $X, X'$ both contain $\{x_1, x_2\}$ and $u \in X \setminus X'$, then $x_1 y_1 u y_2, x_1 y_1 x_2 y_3, \dots, x_1 y_1 x_t y_{t+1}$ form a $B_t$ on $x_1 y_1$.
- **Why the claim fails**: In a non-bipartite graph, $X' \setminus X$ may intersect $N(X)$ (and similarly $N(X')$ may overlap $X$ or $N(X)$), causing the constructed cycles to collide on vertices rather than being internally disjoint.
- **Counterexample (`SpecialFourCycles.lean`)**: For $t = 3$ and every $n \ge 7$, let `cliqueSevenGraph n` be $K_7 \sqcup \overline{K_{n-7}}$ on $\mathrm{Fin}\, n$. It is $B_3$-free (`free_bookCycleGraph_three_cliqueSevenGraph`, since $B_3$ has $8$ non-isolated vertices whereas `cliqueSevenGraph n` has only $7$). Nevertheless, the $4$-cycle on opposite pairs $\{0, 1\}$ and $\{2, 3\}$ belongs to `goodFourCycles (cliqueSevenGraph n) 3` and is witnessed by three distinct good $3$-sets $\{0, 1, 4\}$, $\{0, 1, 5\}$, and $\{0, 1, 6\}$ all containing the same opposite pair $\{0, 1\}$ (`exists_three_good_sets_same_pair_cliqueSevenGraph`), so it is counted $3$ times from $\{0, 1\}$ alone (and $6$ times in total).
- **Formalization**: In `SpecialFourCycles.lean`, both opposite-side collisions (`IsOppositeSpecialPair`) and same-side collisions (`IsSameSideCollisionPair`) are shown to force $d(X) = d(W) = t + 1$, $X \cup N(X) = W \cup N(W)$, and an internal triangle inside $N(X)$ (`IsSpecialCore`). Consequently, Claims 2.6–2.9 apply uniformly to all colliding triples via edge-disjoint $(2t + 1)$-vertex special sets (`disjoint_edges_of_isSpecialSet_ne`), bounding total overcounting by $O_t(e(G)) = o(n^2)$ and establishing Lemma 2.3 (`eventually_goodFourCycleCount_add_mul_sq_ge`) unconditionally.

## Source & Attribution

- **Title**: *The Turán number of the Cartesian product of a star and an edge*
- **Author(s)**: Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin Győri, Casey Tompkins, Yichen Wang
- **Copyright**: Copyright © 2026 Xiamiao Zhao, Xin Cheng, Cheng Chi, Ervin Győri, Casey Tompkins, Yichen Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11366 (`arXiv:2604.11366v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of every compiled theorem, lemma, claim, construction, and proof in `arXiv:2604.11366v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero unproved hypotheses.

All paper-specific declarations reside inside `namespace Papers.arxiv_2604_11366` and are built on canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph`, `SimpleGraph.boxProd`, `SimpleGraph.starGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.IsTree`, `SimpleGraph.extremalNumber`, `SimpleGraph.bipartiteExtremalNumber`, `SimpleGraph.matchingNumber`, and `SimpleGraph.spiderGraph`).

Two reusable extremal graph theory foundations extracted during formalization live in `PaperLib/`:

- `PaperLib/Combinatorics/ExtremalGraphTheory/BipartiteTuran.lean`: bipartite Turán number `SimpleGraph.bipartiteExtremalNumber` and the $C_4$ asymptotic $\mathrm{ex}_{\mathrm{bip}}(n, C_4) = \frac{1}{2\sqrt{2}}(1 + o(1)) n^{3/2}$ via projective-plane polarity graphs.
- `PaperLib/Combinatorics/ExtremalGraphTheory/SpiderTuran.lean`: matching-number edge bound $e(G) \le |V| \nu(G)$ and the spider Turán bound $e(G) \le t |V|$ for graphs avoiding the $t$-legged length-$2$ spider.

## Module Map

| Module | Source Sections | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_11366/Defs.lean` | §1–§2 | `bookCycleGraph` ($B_t = K_2 \square K_{1, t}$), blow-ups (`blowUp`, `weightedBlowUp`, `bipBlowUp`, `randMatchBlowUp`), `codegree`, `IsGoodSet`, `fourCycles`, `goodFourCycleCount`, `bipGoodFourCycleCount`, `auxPairGraph` |
| `Papers/arxiv_2604_11366/CodegreeHypergraph.lean` | §2.3 (Claims 2.2–2.5, Lemmas 2.1–2.2) | Neighborhood spider-freeness, auxiliary hypergraph bounds, `sum_codegree_mul_sub_one_ge` (Lemma 2.1), `sum_goodSet_choose_two_le_bipGoodFourCycleCount`, `bipGoodFourCycleCount_two_eq_sum`, `bipGoodFourCycleCount_ge` (Lemma 2.2) |
| `Papers/arxiv_2604_11366/SpecialFourCycles.lean` | §2.3 (Claims 2.6–2.9, Lemma 2.3) | Unified opposite-side and same-side special-set analysis, `eventually_goodFourCycleCount_add_mul_sq_ge` (Lemma 2.3), and compiling counterexamples for `## Formalization Notes` |
| `Papers/arxiv_2604_11366/LowerBounds.lean` | §2.2 (Claim 2.1) | Balanced blow-up, random-matching blow-up, and unbalanced bipartite blow-up lower bounds for Theorems 1.1, 1.4, and 1.5 |
| `Papers/arxiv_2604_11366/BookUpperBounds.lean` | §3 (Claims 3.1–3.4) | Matching-number bound on $G_{uv}$, $4 N(C_4, G) \le (t - 1) \sum d(u)^2$, star/triangle structure for $B_2$-free graphs, and $8 N(C_4, G)$ upper bound |
| `Papers/arxiv_2604_11366/BookTwoMinDegree.lean` | §3 (Thm 1.1 upper, Lemma 3.1, Thm 1.2) | `eventually_extremalNumber_bookCycleGraph_le`, `eventually_card_edgeFinset_le_of_minDegree_ge` (Lemma 3.1), `eventually_extremalNumber_bookCycleGraph_two_le` (Theorem 1.2) |
| `Papers/arxiv_2604_11366/BipartiteTreeProduct.lean` | §4 (Lemmas 4.1–4.2; Thms 1.3, 4.1–4.2) | Inductive family `IsConstructedBipartiteGraph`, embedding Lemmas 4.1 & 4.2, edge-deletion Theorem 4.2, Theorem 1.3 (restated as Theorem 4.1) for $K_2 \square T$, and $B_t$ specialization |
| `Papers/arxiv_2604_11366/BipartiteBookTwo.lean` | §5 (Lemma 5.1, Thm 1.5 upper) | Blocked-edge $4 N_2(C_4, G)$ bound, codegree bound, `eventually_card_edgeFinset_le_of_isBipartite_free_bookCycleGraph_two` (Lemma 5.1), and Theorem 1.5 upper bound ($0.468$) |
| `Papers/arxiv_2604_11366.lean` | §1 | Umbrella module re-exporting all sub-modules and combined statements `theorem_1_1_odd`, `theorem_1_1_even`, `theorem_1_2`, `theorem_1_3`, `theorem_1_4_odd`, `theorem_1_4_even`, and `theorem_1_5` |
