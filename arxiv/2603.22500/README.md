# Product Range Search Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Oliver Chubet, Niyathi Kukkapalli, Anvi Kudaraya, and
Donald R. Sheehy, *Product Range Search Problem* (`arXiv:2603.22500`).

All theorems in this package are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Product Range Search Problem*
- **Author(s)**: Oliver Chubet, Niyathi Kukkapalli, Anvi Kudaraya, Donald R. Sheehy
- **Copyright**: Copyright © 2026 Oliver Chubet, Niyathi Kukkapalli, Anvi Kudaraya, Donald R. Sheehy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.22500 (`arXiv:2603.22500`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies $(1 + \varepsilon)$-approximate range search in $\ell_\infty$-products of $m$
finite metric spaces $(P, d_1), \dots, (P, d_m)$ of doubling dimensions $\delta_1, \dots, \delta_m$
and spreads $\Delta_1, \dots, \Delta_m$, where a query $(q, r_1, \dots, r_m, \varepsilon)$ asks
for all points in $\bigcap_{i=1}^m B_{d_i}(q, r_i)$ and only points in
$\bigcap_{i=1}^m B_{d_i}(q, (1 + \varepsilon) r_i)$. It develops two data structures built on
compressed greedy trees (net-trees):

1. **Greedy Range Tree (Section 3)**: A cascading $m$-level tree built bottom-up via linear-time
   greedy-tree merging (`lem:construction`), achieving $2^{O(\delta)} n \log^{m-1} \Delta$ space
   and construction time (Theorem 3.1) and $(2 + 1/\varepsilon)^{O(\delta)} \log \Delta + k$
   query time (Theorem 3.2), independent of the query radius aspect ratio $A$.
2. **Greedy Tree on the Product Metric (Section 4)**: A single greedy tree built directly on the
   $\ell_\infty$-product metric $d(x, y) = \max_i d_i(x, y)$, achieving $2^{O(\delta)} n \log n$
   construction time and exact $2n - 1$ node space, with a max-radius priority-queue query
   algorithm achieving $(1 + \varepsilon)$-approximate correctness (Theorem 4.1) and
   $2^{O(\delta)} (1 + A / \varepsilon)^{O(\delta)} \log \Delta + k$ query time (Theorem 4.2),
   where $A = (\max_i r_i) / (\min_i r_i)$.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2603_22500` across the modules in
`Papers/arxiv_2603_22500/`:

- `Basic.lean` — $\ell_\infty$-product metrics (`prodMetricTwo`, `prodMetric`), approximate product
  range search specification (`exactProductRange`, `approxProductRange`,
  `IsApproxProductRangeOutput`), ball- and diameter-doubling dimensions (`doublingDim`,
  `diamDoublingDim`), their factor-of-$2$ equivalence (`doublingDim_le_two_mul_diamDoublingDim`,
  `diamDoublingDim_le_two_mul_doublingDim`), subset monotonicity (`diamDoublingDim_subtype_le`,
  `doublingDim_subtype_le`), spread (`metricSpread`), Lemma 2.1 counterexamples and repairs
  (including `diamDoublingDim_prodMetric_le`), and Lemma 2.2 (Standard Packing Lemma).
- `GreedyPermutation.lean` — Greedy permutations (`IsGreedyPermutation`, `exists_greedyPermutation`),
  binary ball tree carrier (`BallTree`), and structural covering/radius invariants
  (`BallTree.IsGreedyBallTree`).
- `GreedyTree.lean` — Compressed net-tree carrier (`NetTree`), $O(|S|)$ zero-sorting binarization
  (`NetTree.toBallTree`), independent-set packing (`NetTree.toBallTree_independent_packing`,
  Lemma 5.1 of Chubet et al. 2023), height bound (`NetTree.toBallTree_height_le`), and the
  uniform-metric caterpillar height witness (`uniform_metric_caterpillar_height`).
- `MergeState.lean`, `MergeProof.lean`, `MergeStepCand.lean`, `MergeRun.lean` — Local-maximum
  dual-tree merge state machine, full inductive invariant (`MergeInv`), step preservation for all
  three branches (tree split, candidate block/reblock, candidate placement), and termination.
- `GreedyTreeMerge.lean` — Packing-based degree and reblock-log bounds, `mergeNetTrees` with
  $2^{O(\delta)} (|S_1| + |S_2|)$ operation count, balanced divide-and-conquer `buildNetTree` with
  $2^{O(\delta)} |S| \log |S|$ operation count and exact $2|S| - 1$ node count (Lemma 2.3, in both
  `doublingDim` and `diamDoublingDim`).
- `SingleTreeQuery.lean` — Section 4 preprocessing (`singleTreeBuild_steps_le`,
  `singleTreeBuild_steps_le_diam`, `singleTreeBuild_nodeCount`), spread comparison
  (`metricSpread_prodMetric_le_sup`), max-radius priority-queue query algorithms
  (`literalProductRangeQuery`, `productRangeQuery`, `productRangeQueryTwoEps`,
  `productRangeQueryWhile`), Theorem 4.1 counterexamples and repaired correctness.
- `SingleTreeQueryTime.lean` — Internal-subtree bijection, level-by-level packing bound, width,
  output-subtree count, iteration count, Theorem 4.2 total query time (`productRangeQuery_time_le`,
  `productRangeQuery_time_le_maxSpread`, and `_diam` variants), and single-metric specialization
  (`singleMetricQuery_bounds`).
- `SingleTreeQueryWhile.lean` — Width, output-subtree count, iteration count, and Theorem 4.2 total
  query time for the `While H ≠ ∅` variant (`productRangeQueryWhile_time_le`,
  `productRangeQueryWhile_time_le_maxSpread`, `productRangeQueryWhile_time_le_of_pos`, and `_diam`
  variants).
- `GreedyRangeTree.lean` — Recursive `GreedyRangeTree` structure, bottom-up construction
  (`buildGreedyRangeTree`), Theorem 3.1 space and build-time bounds (including `_diam` variants),
  cascading multi-metric query (`queryGreedyRangeTree`), Theorem 3.2 correctness and query-time
  bounds (including `_diam` variant), and the concrete intended-domain joint non-vacuity witness
  (`intended_domain_joint_witness`).

## Main Results

| Source item (`main.tex`, `arXiv:2603.22500`) | Lean declaration(s) (`Papers.arxiv_2603_22500.*`) |
| :--- | :--- |
| Lemma 2.1 — Subadditivity of Dimension (`main.tex:228-231`), Monotonicity, & Ball/Diameter Equivalence | `doublingDim_prodMetric_le`, `doublingDim_prod_le`, `diamDoublingDim_prodMetricTwo_le`, `diamDoublingDim_prodMetric_le`, `diamDoublingDim_subtype_le`, `doublingDim_subtype_le`, `doublingDim_le_two_mul_diamDoublingDim`, `diamDoublingDim_le_two_mul_doublingDim`, `subadditivity_ball_doubling_counterexample`, `subadditivity_open_ball_doubling_counterexample` |
| Lemma 2.2 (`lem:packing`) — Standard Packing Lemma (`main.tex:234-237`) | `standard_packing_lemma`, `standard_packing_lemma_of_two_le`, `standard_packing_lemma_max_one`, `standard_packing_lemma_singleton_counterexample`, `card_le_pow_spread` |
| Greedy permutation existence (`main.tex:241-247`) | `exists_greedyPermutation` |
| Lemma 2.3 (`lem:construction`) — Greedy tree build, merge, and space (`main.tex:295-302`) | `buildNetTree_steps_le`, `buildNetTree_steps_le_diam`, `mergeNetTrees_steps_le`, `mergeNetTrees_steps_le_diam`, `buildNetTree_nodeCount` |
| Theorem 3.1 — Greedy range tree build time and space (`main.tex:163-164, 191, 342-348`) | `buildGreedyRangeTree_space_le`, `buildGreedyRangeTree_space_le_diam`, `buildGreedyRangeTree_time_le`, `buildGreedyRangeTree_time_le_diam`, `buildGreedyRangeTree_time_le_one`, `buildGreedyRangeTree_time_le_one_diam`, `uniform_metric_caterpillar_height` |
| Theorem 3.2 — Greedy range tree query correctness and time (`main.tex:364-417`) | `queryGreedyRangeTree_correct`, `queryGreedyRangeTree_time_le`, `queryGreedyRangeTree_time_le_diam` |
| Section 4 preprocessing and space on product metric (`main.tex:434-436`) | `singleTreeBuild_steps_le`, `singleTreeBuild_steps_le_diam`, `singleTreeBuild_nodeCount` |
| Theorem 4.1 — Single-tree product range query correctness (`main.tex:445-486`) | `productRangeQuery_correct`, `productRangeQueryWhile_correct`, `productRangeQueryTwoEps_correct`, `literalProductRangeQuery_counterexample`, `literalProductRangeQuery_root_guard_counterexample` |
| Theorem 4.2 — Single-tree product range query time (`main.tex:547-560`) | `productRangeQuery_time_le`, `productRangeQuery_time_le_maxSpread`, `productRangeQuery_time_le_diam`, `productRangeQuery_time_le_maxSpread_diam`, `productRangeQueryWhile_time_le`, `productRangeQueryWhile_time_le_maxSpread`, `productRangeQueryWhile_time_le_of_pos`, `productRangeQueryWhile_time_le_diam`, `productRangeQueryWhile_time_le_maxSpread_diam`, `metricSpread_prodMetric_le_sup` |
| Intended-domain joint witness (all headline theorems) | `intended_domain_joint_witness` |

## Formalization Notes

During formalization of `arXiv:2603.22500`, four places where the literal statement in
`main.tex` requires a mild clarification or sharpening were
identified, witnessed by compiling counterexamples, and paired with sharp repaired theorems:

1. **Lemma 2.1 — Ball-doubling subadditivity on a shared finite point set (`main.tex:228-231`,
   `arXiv:2603.22500`)**: Under the ball-covering definition of doubling constant on `main.tex:225`
   (where half-radius covering balls are centered at points of `P`), the literal inequality
   $\dim(P, d) \le \dim(P, d_1) + \dim(P, d_2)$ can fail when the coordinate covers use pairs of
   centers whose Cartesian product does not appear in $P$. This is witnessed on a 10-point subset
   of $\mathbb{Z}^2$ for both closed and open balls by
   `Papers.arxiv_2603_22500.subadditivity_ball_doubling_counterexample` and
   `Papers.arxiv_2603_22500.subadditivity_open_ball_doubling_counterexample` (where
   $\rho(d_1) \le 3$ and $\rho(d_2) \le 3$ so $\delta_1 + \delta_2 \le \log_2 9$, while
   $\rho(P, d) \ge 10 > 9$ so $\mathrm{ddim}(P, d) \ge \log_2 10 > \delta_1 + \delta_2$). Three sharp
   repairs are proved:
   - `Papers.arxiv_2603_22500.doublingDim_prodMetric_le`: $\dim(P, d) \le 2 \sum_{i=1}^m \dim(P, d_i)$
     on the same finite set $P$ (refining to radius $r / 4$ so every non-empty product cell can be
     re-centered at a point of $P$, keeping all downstream $2^{O(\delta)}$ asymptotics unchanged);
   - `Papers.arxiv_2603_22500.doublingDim_prod_le`: exact subadditivity
     $\dim(P_1 \times P_2, d_\infty) \le \dim(P_1, d_1) + \dim(P_2, d_2)$ on the full Cartesian
     product;
   - `Papers.arxiv_2603_22500.diamDoublingDim_prodMetricTwo_le` and
     `Papers.arxiv_2603_22500.diamDoublingDim_prodMetric_le`: exact subadditivity on the same
     set $P$ under the diameter-based doubling dimension (`diamDoublingDim`).

   In addition, subset monotonicity (`Papers.arxiv_2603_22500.diamDoublingDim_subtype_le` with
   factor $1$ and `Papers.arxiv_2603_22500.doublingDim_subtype_le` with factor $2$) and the
   factor-of-$2$ equivalence between ball-covering and diameter-based doubling dimensions
   (`Papers.arxiv_2603_22500.doublingDim_le_two_mul_diamDoublingDim`,
   `Papers.arxiv_2603_22500.diamDoublingDim_le_two_mul_doublingDim`) are proved, along with
   `diamDoublingDim`-parameterized versions of all downstream build, space, and query-time bounds.

2. **Lemma 2.2 (`lem:packing`) — Singleton edge case when $4R < r$ (`main.tex:234-237`,
   `arXiv:2603.22500`)**: When $|Z| = 1$, $Z$ is vacuously $r$-packed for arbitrarily large $r > 0$,
   so for $4R < r$ the right-hand side $(4R / r)^\delta$ is strictly less than $1 = |Z|$, as
   witnessed by `Papers.arxiv_2603_22500.standard_packing_lemma_singleton_counterexample`. The
   formalization proves the exact bound under `r ≤ 4 * R` (`Papers.arxiv_2603_22500.standard_packing_lemma`),
   unconditionally whenever `2 ≤ Z.card` (`Papers.arxiv_2603_22500.standard_packing_lemma_of_two_le`),
   and unrestrictedly as `|Z| ≤ max 1 ((4 * R / r) ^ δ)`
   (`Papers.arxiv_2603_22500.standard_packing_lemma_max_one`).

3. **Theorem 3.1 — Dimension dependence in space and notation harmonization (`main.tex:339, 342-348`
   vs. `main.tex:163-164, 191`, `arXiv:2603.22500`)**: While the introduction (`main.tex:163-164`)
   and Table 1 (`main.tex:191`) state $2^{O(\delta)} n \log^{m-1} \Delta$ space with
   $\delta = \sum_{i=1}^m \delta_i$, `main.tex:346` omits the $2^{O(\delta)}$ factor and
   `main.tex:339` writes $\delta = \max_i \delta_i$. On the uniform metric on $2^k$ points, the
   spread is $\Delta = 1$ and the doubling dimension is $\delta = k$, yet the canonical binary
   greedy tree is a caterpillar of exact height $2^\delta - 1$
   (`Papers.arxiv_2603_22500.uniform_metric_caterpillar_height`), so the $2^{O(\delta)}$ factor
   in tree height and multi-level storage is inherent. Accordingly,
   `Papers.arxiv_2603_22500.buildGreedyRangeTree_space_le` and
   `Papers.arxiv_2603_22500.buildGreedyRangeTree_time_le` prove the $2^{O(\delta)} n (\log_2 \Delta + 4)^{m-1}$
   bounds with $\delta = \sum_{i=1}^m \delta_i$ matching `main.tex:163-164, 191` (with the
   $m = 1$ base case $2^{O(\delta_1)} n \log n$ recorded separately in
   `Papers.arxiv_2603_22500.buildGreedyRangeTree_time_le_one`).

4. **Theorem 4.1 — Step 1 root guard, factor-of-$2$ stopping threshold, and `While H ≠ ∅` variant
   (`main.tex:445-486`, `arXiv:2603.22500`)**: In the query algorithm of `main.tex:445-460`, two
   boundary details affect literal $(1 + \varepsilon)$-approximate correctness:
   - In Step 3 (`main.tex:484-485`), a node $v \in H$ satisfies $d_i(q, v) \le r_i + r$ and
     $d_i(v, x) \le r$ for $x \in \mathrm{pts}(v)$, so the triangle inequality gives
     $d_i(q, x) \le r_i + 2r$ rather than $r_i + r$. Stopping at $r \le \varepsilon r_i$ therefore
     only ensures $d_i(q, x) \le (1 + 2\varepsilon) r_i$. On the 3-point 1D metric space
     $\{0, 95, 98.9\}$ equipped with a valid `NetTree`,
     `Papers.arxiv_2603_22500.literalProductRangeQuery_counterexample` proves that stopping at
     $r > \varepsilon r_1$ with $(q = 0, r_1 = 64, \varepsilon = 1/2)$ outputs $98.9$ at distance
     $98.9 > 96 = (1 + \varepsilon) r_1$.
   - In Step 1 (`main.tex:447`), inserting the root into $H$ without checking
     $\forall i,\; d_i(q, \mathrm{root}) \le r_i + r_{\mathrm{root}}$ allows Step 3 to output a
     distant singleton tree (`rad = 0`) after zero loop iterations, as witnessed by
     `Papers.arxiv_2603_22500.literalProductRangeQuery_root_guard_counterexample`.

   Three complementary formulations are formalized:
   - Adding the root guard and tightening the loop guard to $2r > \varepsilon r_i$
     (`Papers.arxiv_2603_22500.productRangeQuery`) achieves exact $(1 + \varepsilon)$-approximate
     correctness (`Papers.arxiv_2603_22500.productRangeQuery_correct`) with the same asymptotic
     query time (`Papers.arxiv_2603_22500.productRangeQuery_time_le`).
   - Running the unconditional `While H ≠ ∅` loop without an early-exit radius check or root guard
     (`Papers.arxiv_2603_22500.productRangeQueryWhile`) also achieves exact
     $(1 + \varepsilon)$-approximate correctness (`Papers.arxiv_2603_22500.productRangeQueryWhile_correct`)
     and the same $2^{O(\delta)} (1 + A / \varepsilon)^{O(\delta)} \log \Delta + k$ query time for
     $0 < \varepsilon \le 1$ (`Papers.arxiv_2603_22500.productRangeQueryWhile_time_le`, and
     $2^{O(\delta)} (1 + A + A / \varepsilon)^{O(\delta)} \log \Delta + k$ for all $\varepsilon > 0$
     in `Papers.arxiv_2603_22500.productRangeQueryWhile_time_le_of_pos`).
   - Keeping the literal threshold $r > \varepsilon r_i$ with the root guard
     (`Papers.arxiv_2603_22500.productRangeQueryTwoEps`) achieves exact
     $(1 + 2\varepsilon)$-approximate correctness
     (`Papers.arxiv_2603_22500.productRangeQueryTwoEps_correct`).
