# Efficient Cover Construction for Ball Mapper via Accelerated Range Queries (`arXiv:2601.01405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, cover-construction algorithms, coloring
regularity bounds, and accelerated range-query correctness results in Sections 2 and 3 of
*Efficient Cover Construction for Ball Mapper via Accelerated Range Queries* by Jay-Anne
Bulauan and John Rick Manzanares (`arXiv:2601.01405v1`; later arXiv revisions were retitled
*Exact and Approximate Range Queries in Ball Mapper*), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope note:** All mathematical definitions, algorithms, and propositions in Sections 2 and
> 3 of `arXiv:2601.01405v1` are formalized. Propositions 2.4 and 2.5 are formalized with their
> sharp repaired bounds (`2 k ε` and `4 k ε`), accompanied by compiling mean-coloring
> counterexamples to the unrepaired bounds (`k ε` and `2 k ε`), sharpness proofs, and
> center-point companions; Farthest Point Sampling boundary and uniqueness remarks in
> Section 2.2 are similarly analyzed with compiling witnesses (see
> [Formalization Notes](#formalization-notes)). Section 4 reports empirical
> Python/scikit-learn/FAISS runtime, speedup, peak memory, and log-log regression benchmarks
> and is outside the scope of formal proof.

## Source & Attribution

- **Title**: *Efficient Cover Construction for Ball Mapper via Accelerated Range Queries*
- **Author(s)**: Jay-Anne Bulauan, John Rick Manzanares
- **Copyright**: Copyright © 2026 Jay-Anne Bulauan, John Rick Manzanares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.01405v1 (`arXiv:2601.01405v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Upstream Carriers Reused

- **Mathlib:** `MetricSpace`, `Metric.ball`, `Metric.closedBall`, `AbstractSimplicialComplex`,
  `Geometry.AbstractSimplicialComplex.ofSimpleGraph`, `SimpleGraph`, `LipschitzWith`,
  `EuclideanSpace`, `InnerProductSpace`, `Matrix`.
- **TauCeti:** `AbstractSimplicialComplex.skeleton` (`TauCeti.AlgebraicTopology.SimplicialComplex.Skeleton`).

## Module Structure & Source Correspondence

| Source item (`arXiv:2601.01405v1`) | Module | Main Lean declaration(s) in `Papers.arxiv_2601_01405` |
| :--- | :--- | :--- |
| Section 2.1, Definition 2.1 (`ε`-net & ball cover) | `Defs.lean` | `IsEpsilonNet`, `IsEpsilonNet.iUnion_ball_eq_univ` |
| Section 2.1, Definition 2.2 (nerve, `k`-skeleton & Ball Mapper graph) | `Defs.lean` | `coverNerve`, `epsilonNetNerve`, `simplexDim`, `mem_skeleton_iff_simplexDim`, `ballMapperGraph`, `ofSimpleGraph_ballMapperGraph_eq_skeleton` |
| Sections 2.2 & 2.3 (greedy `ε`-net & order dependence) | `EpsilonNet.lean` | `greedyEpsilonNetList`, `isEpsilonNet_greedyEpsilonNet`, `exists_finset_isEpsilonNet`, `greedyEpsilonNet_order_dependent` |
| Sections 2.2 & 2.3 (Farthest Point Sampling) | `EpsilonNet.lean` | `distToLandmarks`, `IsFarthestPoint`, `FpsRun`, `exists_fpsRun`, `FpsRun.isEpsilonNet`, `exists_fpsStrictRun`, `FpsStrictRun.closed_cover_and_strict_sep`, `fps_strict_threshold_not_open_epsNet`, `fps_not_unique` |
| Section 2.3, Definition 2.3 & coloring examples | `Defs.lean`, `Coloring.lean` | `landmarkBall`, `meanColoring`, `minColoring`, `maxColoring`, `rangeColoring`, `varianceColoring`, `IsRangeBoundedColoring`, `lipschitzWith_iff_abs_sub_le`, `isRangeBoundedColoring_meanColoring`, `isRangeBoundedColoring_convexCombination`, `not_isRangeBoundedColoring_rangeColoring`, `not_isRangeBoundedColoring_varianceColoring` |
| Section 2.3, Proposition 2.4 | `Coloring.lean` | `prop_2_4_repaired`, `prop_2_4_repaired_pointwise`, `prop_2_4_sharp`, `abs_sub_coloring_landmark_le`, `prop_2_4_counterexample` |
| Section 2.3, Proposition 2.5 | `Coloring.lean` | `prop_2_5_repaired`, `prop_2_5_sharp`, `abs_sub_landmark_adj_le`, `prop_2_5_counterexample`, `ballMapper_coloring_joint_nonvacuity_and_refutation` |
| Section 3.1 (ball tree, pruning, range query & scikit-learn construction) | `RangeQuery.lean` | `BallTree`, `ball_disjoint_closedBall_of_sub_gt`, `BallTree.rangeQuery`, `BallTree.mem_rangeQuery_iff`, `buildBallTree`, `buildBallTree_spec`, `buildBallTree_rangeQuery_exact`, `ballTreeGreedyEpsilonNetList_eq`, `ballTree_rangeQuery_nonvacuity` |
| Section 3.2 (squared Euclidean distance & matrix formulation) | `RangeQuery.lean` | `euclidean_dist_eq_sqrt_sum_sq`, `innerProduct_dist_sq_eq`, `euclidean_dist_sq_eq`, `euclidean_dist_lt_iff_alg`, `euclidean_dist_le_iff_alg`, `batch_euclidean_dist_sq_eq_matrix` |

## Formalization Notes

1. **Proposition 2.4 factor of `2` (Section 2.3, `arXiv:2601.01405v1`):**
   The preprint states `max_{x ∈ X_i} |f(x) - c(l_i)| ≤ k ε` for a `k`-Lipschitz function `f`
   and any coloring `c(l_i) ∈ [min_{X_i} f, max_{X_i} f]`, treating pairs `x, x_i ∈ X_i` as
   having `d(x, x_i) < ε`. Because `X_i = X ∩ B(l_i, ε)` is an open ball of radius `ε`, its
   diameter can approach `2 ε` (`d(x, y) ≤ d(x, l_i) + d(l_i, y) < 2 ε`). On the 7-point
   space `{-0.9, -0.8, 0, 0.9, 1.8, 2.6, 2.7} ⊂ ℝ` with `ε = 1`, `1`-net `{0, 1.8}`,
   `1`-Lipschitz `f(x) = x`, and the canonical mean coloring `c(0) = -0.2`, we have
   `|f(0.9) - c(0)| = 1.1 > 1 = k ε` (`Papers.arxiv_2601_01405.prop_2_4_counterexample`,
   packaged with non-vacuity in `ballMapper_coloring_joint_nonvacuity_and_refutation`).
   - **Sharp repair:** `prop_2_4_repaired` proves `max_{x ∈ X_i} |f(x) - c(l_i)| ≤ 2 k ε`
     (strictly `< 2 k ε` for `k > 0`), and `prop_2_4_sharp` proves the factor `2` is tight.
   - **Center-point companion:** `abs_sub_coloring_landmark_le` recovers `|f(l_i) - c(l_i)| ≤ k ε`
     specifically at the landmark center `l_i`.

2. **Proposition 2.5 factor of `2` (Section 2.3, `arXiv:2601.01405v1`):**
   Applying Proposition 2.4 twice across a point `x ∈ X_i ∩ X_j` for an edge `(l_i, l_j)` of
   the Ball Mapper graph yields `|c(l_i) - c(l_j)| ≤ 4 k ε` rather than `2 k ε`. On the same
   7-point space above with edge `(0, 1.8)` witnessed by `0.9 ∈ X_0 ∩ X_{1.8}` and mean
   coloring `c(0) = -0.2`, `c(1.8) = 2.0`, we have `|c(0) - c(1.8)| = 2.2 > 2 = 2 k ε`
   (`Papers.arxiv_2601_01405.prop_2_5_counterexample`).
   - **Sharp repair:** `prop_2_5_repaired` proves `|c(l_i) - c(l_j)| ≤ 4 k ε` (strictly
     `< 4 k ε` for `k > 0`), and `prop_2_5_sharp` proves the factor `4` is tight.
   - **Center-value companion:** `abs_sub_landmark_adj_le` proves `|f(l_i) - f(l_j)| ≤ 2 k ε`
     for the values of `f` at adjacent landmarks.

3. **Farthest Point Sampling inclusion threshold (Section 2.2, Step 4, `arXiv:2601.01405v1`):**
   Step 4 of Section 2.2 adds `x*` when `min_{l ∈ L} d(x*, l) > ε`. With strict inequality,
   FPS produces a closed-ball `ε`-cover with strict separation `d(l₁, l₂) > ε`
   (`FpsStrictRun.closed_cover_and_strict_sep`), but on `X = {0, 1} ⊂ ℝ` with `ε = 1` and
   `x₀ = 0`, it halts at `L = {0}`, leaving `1` outside the open ball `B(0, 1)` of Definition
   2.1 (`Papers.arxiv_2601_01405.fps_strict_threshold_not_open_epsNet`). Changing the
   inclusion test to `min_{l ∈ L} d(x*, l) ≥ ε` guarantees termination and a valid open-ball
   `ε`-net on every finite metric space (`exists_fpsRun`, `FpsRun.isEpsilonNet`).

4. **Farthest Point Sampling non-uniqueness under ties (Sections 2.2 and 2.3, `arXiv:2601.01405v1`):**
   Section 2.2 states that FPS determines a unique landmark set for a given dataset and metric.
   When `arg max` has ties (even with a fixed initial landmark `x₀`), distinct tie choices can
   lead to distinct terminal landmark sets: on `{(0, 0), (2, 1/2), (2, -1/2)} ⊂ ℝ²` with
   `x₀ = (0, 0)` and `ε = 2`, both `{x₀, (2, 1/2)}` and `{x₀, (2, -1/2)}` are valid terminal
   FPS runs under both `≥ ε` and `> ε` (`Papers.arxiv_2601_01405.fps_not_unique`).
