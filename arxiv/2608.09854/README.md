# On the Spanning Ratio of the Greedy Triangulation for Convex Point Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Spanning Ratio of the Greedy Triangulation for Convex Point Sets*
(`arXiv:2608.09854`), proving unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) that every greedy triangulation of a finite planar point set in
convex position is a `κ`-spanner with

$$\kappa = 6 + \frac{72}{17} + \sqrt{2} + 2\sqrt{9 + \frac{144}{289}} < 17.814 < 18.$$

## Source & Attribution

- **Title**: *On the Spanning Ratio of the Greedy Triangulation for Convex Point Sets*
- **Author(s)**: Prosenjit Bose, Jean Lou de Carufel, Anil Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous
- **Copyright**: Copyright © 2026 Prosenjit Bose, Jean Lou de Carufel, Anil Maheshwari, Bobby Miraftab, Michiel Smid, Leonidas Theocharous (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09854 (`arXiv:2608.09854v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2608_09854` and are exported through
`Papers/arxiv_2608_09854.lean`:

- `Papers/arxiv_2608_09854/Defs.lean`: Euclidean plane alias `Point := EuclideanSpace ℝ (Fin 2)`,
  orientation determinant `orient`, open-segment crossing `SegmentsCross`, deterministic greedy
  triangulation `greedyTriangulation` over arbitrary nondecreasing edge orderings `IsGreedyOrder`,
  Observation 3 (`obs:blocker`), polygonal chain and walk lengths, shortest-path distance
  `graphDist`, `IsTSpanner`, and `kappaGT`.
- `Papers/arxiv_2608_09854/ConvexPolygon.lean`: cyclic order `CycOrder` on `Fin n`,
  counterclockwise convex polygon representation `CCWPolygon`, diagonal-crossing interleaving
  (`segmentsCross_iff_interleave`), hull paths and walks, existence of `CCWPolygon` via algebraic
  slope sorting (`exists_ccwPolygon`), and connectedness (`greedyTriangulation_reachable`).
- `Papers/arxiv_2608_09854/ChainBounds.lean`: Observation 1 (`obs:triangle`), Observation 2
  (`obs:convex-chain`), Observation 5 (`obs:short-subchains`), and rectangle perimeter bounds for
  strictly convex chains (`hullPath_length_le_rect_per`).
- `Papers/arxiv_2608_09854/BoundedAngle.lean`: Lemma 1 (`lem:bounded-angle`) and Corollary 1
  (`cor:bounded-angle`).
- `Papers/arxiv_2608_09854/Rectangle.lean`: orientation-preserving planar rigid motions
  (`RigidMotion`), vertical reflection (`reflectY`), Observation 4 (`obs:path-in-triangle`), and
  Lemma 2 (`lem:rectangle`).
- `Papers/arxiv_2608_09854/LocalChains.lean`: `LocalChainsConfig` and Lemma 3 (`lem:local-chains`).
- `Papers/arxiv_2608_09854/MetricAndBridge.lean`: regions `Q₁`, `Q₂`, `R₁`, `R₂`, `R₃`, `R₄`,
  Observation 6 (`obs:metric-bounds`), cyclic arc characterizations, Lemma 4
  (`lem:bridge-short-path`), and Lemma 5 (`lem:R1-nonempty`).
- `Papers/arxiv_2608_09854/Sweeps.lean`: left-to-right and right-to-left sweeps, Lemma 6
  (`lem:left-sweep-properties`), Lemma 7 (`lem:right-sweep`), and Lemma 8 (`lem:bridge-exists`).
- `Papers/arxiv_2608_09854/Main.lean`: Theorem 1 (`thm:main`) and concrete 4-point non-vacuity
  witness `unitSquare_nonvacuity_witness`.

## Upstream Reuse

- Reuses `EuclideanGeometry.IsInConvexPosition` from
  `PaperLib.Geometry.Euclidean.PointVisibility.Basic` together with canonical `Mathlib` types
  (`EuclideanSpace ℝ (Fin 2)`, `SimpleGraph`, `SimpleGraph.Walk`, `Sym2`, `convexHull`,
  `openSegment`, `AffineMap.lineMap`, `EuclideanGeometry.angle`, `InnerProductGeometry.angle`).

## Statement Mapping (`main.tex`)

All 16 compiled claims in `main.tex` are formalized with zero `sorry`s:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2608_09854`) | Notes |
| :--- | :--- | :--- |
| Theorem 1 (`thm:main`, L116–127) | `greedyTriangulation_spanning_ratio`, `greedyTriangulation_is_eighteen_spanner`, `kappaGT_lt`, `kappaGT_lt_eighteen` | Proves `IsTSpanner P T kappaGT` and `IsTSpanner P T 18` for any finite `P` in convex position and any greedy edge ordering `L`. |
| Observation 1 (`obs:angle` / `obs:triangle`, L169–175) | `dist_add_dist_le_div_sin_half_angle` | Exact statement for `0 < φ < π`. |
| Observation 2 (`obs:chain-triangle` / `obs:convex-chain`, L186–192) | `convexChain_length_le_triangle_sides` | Exact statement for strictly convex chains inside `convexHull ℝ {p, x, q}`. |
| Observation 3 (`obs:blocker`, L202–206) | `greedyTriangulation_exists_blocker` | Exact statement for arbitrary deterministic tie-breaking `IsGreedyOrder P L`. |
| Lemma 1 (`lem:bounded-angle`, L277–287) | `CCWPolygon.exists_hullPath_le_of_angle_le`, `CCWPolygon.graphDist_le_of_angle_le` | Both hull-path and triangulation-distance forms. |
| Corollary 1 (`cor:bounded-angle`, L334–342) | `CCWPolygon.graphDist_le_of_angle_le_two_thirds_pi` | Proves `d_T(u, v) ≤ (√2 + √6)|uv|` for all `u, v` and strict `d_T(u, v) < 4|uv|` for `u ≠ v`. |
| Observation 4 (`obs:path-in-triangle`, L351–355) | `CCWPolygon.existsUnique_hullPath_subset_triangle` | Exact unique-path triangle containment when supporting lines intersect. |
| Lemma 2 (`lem:rectangle`, L374–385) | `CCWPolygon.hullPath_le_sqrt290_or_exists_rigidMotion_rect` | Generalizes Lemma 2 by omitting the unused angle hypotheses `∠ u > 2π/3` and `∠ v > 2π/3`. |
| Observation 5 (`obs:short-subchains`, L464–471) | `xMonotone_convexChain_length_le` | Exact bound `bL + |x_z| + 3hL + |y_z|`. |
| Lemma 3 (`lem:local-chains`, L482–489) | `CCWPolygon.local_chains_of_rectangle`, `LocalChainsConfig.arcs_meet_short_sides`, `LocalChainsConfig.mem_Q2_isLower_or_isUpper` | Extracts the two strictly `x`-monotone chains `isUpper` and `isLower` meeting both short sides of `Q₂` and separating `u, v`. |
| Observation 6 (`obs:metric-bounds`, L565–589) | `dist_lt_of_inQ1`, `dist_lt_of_inR1_or_inR2`, `dist_lt_of_inR3_or_inR4`, `dist_lt_of_inR1_of_x_le`, `dist_lt_of_inR4_of_x_ge`, `dist_lt_of_inR4_not_inR1`, `dist_lt_of_inR1_not_inR4`, `dist_gt_of_inQ1_outsideQ2`, `dist_gt_of_leftOfQ2_inR4`, `dist_gt_of_rightOfQ2_inR1`, `dist_gt_of_leftOfQ2_rightOfQ2` | All 7 metric bounds (1)–(7) and their symmetric counterparts. |
| Lemma 4 (`lem:bridge-short-path`, L651–665) | `LocalChainsConfig.graphDist_le_kappaGT_of_bridge` | Exact bound `d_T(u, v) ≤ κ L` from any bridge in `Q₂`. |
| Lemma 5 (`lem:R1-nonempty`, L706–713) | `LocalChainsConfig.exists_mem_R1_of_no_bridge` | Proves `∃ k, inR1 cfg.L (C.pt k)` when no bridge exists. |
| Lemma 6 (`lem:left-sweep-properties`, L789–799) | `LocalChainsConfig.leftSweep_properties` | Proves both (i) `leftOfQ2` for every `rᵢ` and (ii) existence of `sₖ ∈ Q₁ ∩ (V(A) ∪ V(B))`. |
| Lemma 7 (`lem:right-sweep`, L877–889) | `LocalChainsConfig.right_sweep_of_left_sweep` | Proves both (i) `sₖ ∈ V(A)` and (ii) `sₖ ∈ V(B)` (using `reflectYConfig` symmetry). |
| Lemma 8 (`lem:bridge-exists`, L1031–1033) | `LocalChainsConfig.exists_bridge` | Proves `cfg.HasBridge L_ord`. |
