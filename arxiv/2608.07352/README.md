# Learning Nearest-Neighbor Maps from Adaptive Queries (`arXiv:2608.07352`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hadley Black and Geelon So, *"Learning Nearest-Neighbor Maps from Adaptive Queries"* (`arXiv:2608.07352`, August 8, 2026).

All declarations live in `namespace Papers.arxiv_2608_07352` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms.

## Source & Attribution

- **Title**: *Learning Nearest-Neighbor Maps from Adaptive Queries*
- **Author(s)**: Hadley Black, Geelon So
- **Date**: August 8, 2026
- **Copyright**: Copyright © 2026 Hadley Black, Geelon So (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.07352 (`arXiv:2608.07352v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

- `Papers/arxiv_2608_07352.lean`: Root export module importing all components below.
- `Papers/arxiv_2608_07352/Defs.lean`: Nearest-neighbor maps (`IsNearestNeighborMap`), kissing configurations and kissing number (`IsKissingConfig`, `kissingNumber`, `euclideanKissingNumber`), Hadwiger's `3^d` upper bound (`kissingNumber_le_three_pow`), Voronoi cells (`voronoiCell`, `voronoiCell_query_observation`), finite sequences (`FinSeq`), and adaptive deterministic/randomized query algorithms (`AdaptiveQueryAlg`, `RandomizedQueryAlg`).
- `Papers/arxiv_2608_07352/UpperBound.lean`: Tangent-ball covering (`tangent_ball_covering`), the Voronoi cell-covering algorithm (`voronoiCoveringAlg`, `voronoiCoveringAlg_terminates`), its seeded variant (`voronoiCoveringFromInitAlg`, `voronoiCoveringFromInitAlg_terminates`), and the minimax upper bound (`characterization_upper_bound`).
- `Papers/arxiv_2608_07352/LowerBoundEngine.lean` & `Papers/arxiv_2608_07352/LowerBoundMeasurability.lean`: Shared query-by-query adaptive simulator, product-measure disintegration, Yao's minimax averaging lemma (`yao_lower_bound`), Pascal-identity adaptive lower bounds (`pascal_hitAll_bound`, `neverHit_recovery_measure_zero`, `pascal_discrete_recovery_bound`), and joint Borel measurability (`measurableSet_recovery_param`).
- `Papers/arxiv_2608_07352/SegmentLowerBound.lean`: One-dimensional sentinel-block `Ω(n)` adaptive query lower bound (`segment_lower_bound`, `segment_lower_bound_inner`).
- `Papers/arxiv_2608_07352/WorstCaseLowerBound.lean`: Probability-1 online miss-adversary lower bound (`characterization_lower_bound`) and constant/positive-probability minimax lower bounds (`worst_case_lower_bound`, `worst_case_lower_bound_of_pos_prob`).
- `Papers/arxiv_2608_07352/SphericalCap.lean`: Spherical cap surface-area bound (`spherical_cap_surface_area_bound`, `spherical_cap_uniform_bound`), uniform sphere atomlessness (`uniformSphereMeasure_singleton_eq_zero`), and verified numerical exponent inequalities (`two_rpow_02075_le_four_thirds_rpow`, `two_rpow_00156_le_cone_base_rpow`).
- `Papers/arxiv_2608_07352/EuclideanBallLowerBound.lean`: Exponential `Ω(n + 2^{0.2075 d})` adaptive query lower bounds in the closed Euclidean unit ball (`lower_bound_ball_exp`, `lower_bound_ball`, `lower_bound_nice_ball`).
- `Papers/arxiv_2608_07352/EuclideanConeHelper.lean` & `Papers/arxiv_2608_07352/EuclideanConeLowerBound.lean`: Truncated-cone geometry (`euclideanCone`, `truncatedCone`, `isCompact_euclideanCone`), `d = 2` boundary counterexample (`coneLBhelper_counterexample_dim_two`) and sharp `d ≥ 3` repair (`cone_lb_helper`) for Claim 3.4 (`clm:coneLBhelper`), and `Ω(n · 2^{0.0156 d})` cone lower bounds (`lower_bound_cone`, `lower_bound_nice_cone`, `lower_bound_nice_domains`).
- `Papers/arxiv_2608_07352/SphereRandomTest.lean` & `Papers/arxiv_2608_07352/SphereDimReduction.lean`: Sphere inner-product geometry (`sphere_dist_sq_eq`, `inner_eq_of_mem_affineSpan_orthogonal`), one-step random test (`random_test_prob_one`), randomized dimension reduction (`dimReductionAlg`, `dim_reduction_sphere`), and the specialized sphere algorithm (`sphereSpecializedAlg`, `sphere_specialized_alg`).
- `Papers/arxiv_2608_07352/Main.lean`: Combined minimax characterization (`characterization`) and unconditional non-degenerate joint-hypothesis non-vacuity witnesses on `ℝ³` (`nonvacuity_ball_and_voronoi`, `nonvacuity_cone`, `nonvacuity_sphere_dim_reduction`).

## Formalized Results

All Lean declarations are in `namespace Papers.arxiv_2608_07352`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`def:kissing`, `main.tex:207`) | `IsKissingConfig`, `kissingNumber`, `euclideanKissingNumber`, `kissingNumber_le_three_pow` | `Defs` |
| Equation (1) (`eq:Voronoi`, `main.tex:321`) | `voronoiCell` | `Defs` |
| Observation 2.1 (`obs:alg`, `main.tex:326`) | `voronoiCell_query_observation` | `Defs` |
| Lemma 2.2 (`lem:tangent-cover`, `main.tex:340`) | `tangent_ball_covering` | `UpperBound` |
| Algorithm 1 (`alg:Voronoi`, `main.tex:353`) | `voronoiCoveringAlg`, `voronoiCoveringAlg_terminates`, `voronoiCoveringFromInitAlg` | `UpperBound` |
| Theorem 1.2 (`thm:characterization`, `main.tex:220`) | `characterization_upper_bound`, `characterization_lower_bound`, `characterization` | `UpperBound`, `WorstCaseLowerBound`, `Main` |
| Theorem 2.3 (`thm:worst-case-lower-bound`, `main.tex:405`) | `worst_case_lower_bound`, `worst_case_lower_bound_of_pos_prob` | `WorstCaseLowerBound` |
| Theorem 3.1 (`thm:lower-bound-ball`, `main.tex:444`) | `lower_bound_ball_exp`, `lower_bound_ball` | `EuclideanBallLowerBound` |
| Lemma 3.2 (`lem:spherical-cap`, `main.tex:461`, `716`) | `spherical_cap_surface_area_bound`, `spherical_cap_uniform_bound` | `SphericalCap` |
| Claim 3.4 (`clm:coneLBhelper`, `main.tex:609`) | `coneLBhelper_counterexample_dim_two` (`d = 2` boundary), `cone_lb_helper` (`d ≥ 3` repair) | `EuclideanConeHelper` |
| Theorem 3.3 (`thm:lower-bound-cone`, `main.tex:496`) | `lower_bound_cone` (all `d ≥ 2`, `0 < h ≤ ∞`, `n ≥ 4`) | `EuclideanConeLowerBound` |
| Theorem 1.3 (`thm:lower-bound-nice-domains`, `main.tex:266`) | `lower_bound_nice_ball`, `lower_bound_nice_cone`, `lower_bound_nice_domains` | `EuclideanBallLowerBound`, `EuclideanConeLowerBound` |
| Equation (5) (`eq:x0`, `main.tex:646`) | `sphere_dist_sq_eq`, `inner_eq_of_mem_affineSpan_orthogonal` | `SphereRandomTest` |
| Lemma 4.1 (`lem:random-test`, `main.tex:653`) | `random_test_prob_one`, `random_test_new_point_prob_one` | `SphereRandomTest` |
| Lemma 1.4 (`lem:dim-reduction`, `main.tex:284`) | `dimReductionAlg`, `dim_reduction_sphere` | `SphereDimReduction` |
| Corollary 1.5 (`cor:sphere-alg`, `main.tex:293`) | `sphereSpecializedAlg`, `sphere_specialized_alg` | `SphereDimReduction` |

## Formalization Notes

- **Dimension boundary in Claim 3.4 (`clm:coneLBhelper`, `main.tex:609`, `arXiv:2608.07352`)**:
  In Section 3.2, Claim 3.4 (`clm:coneLBhelper`) states that there exist constants $c_1, c_2 > 0$ such that any randomized adaptive algorithm finding $x_U = (1, u)$ ($u \in \mathbb{S}^{d-2}$) using nearest-neighbor queries in the truncated cone $T_d \subset \mathbb{R}^d$ with probability at least $1/10$ requires at least $c_1 \exp(c_2 d)$ queries. At the boundary dimension $d = 2$, the cross-sectional sphere $\mathbb{S}^{d-2} = \mathbb{S}^0 = \{-1, +1\} \subset \mathbb{R}^1$ has only two elements. Consequently, the fair-coin $0$-query randomized algorithm that outputs $(1, +1)$ or $(1, -1)$ with probability $1/2$ each recovers $x_U$ with probability $1/2 \ge 1/10$ for every $u \in \mathbb{S}^0$ and every nearest-neighbor oracle on $T_2$ using $M = 0$ queries, which is strictly smaller than $c_1 \exp(2 c_2) > 0$ for every $c_1, c_2 > 0$.
  - `Papers.arxiv_2608_07352.coneLBhelper_counterexample_dim_two` formally verifies this $d = 2$ counterexample under standard Lean axioms (`0` queries, measurable fair-coin learner, explicit oracle non-vacuity, success probability $\ge 1/10$ for every $u \in \mathbb{S}^0$, and negation of $c_1 \exp(2 c_2) \le 0$).
  - `Papers.arxiv_2608_07352.cone_lb_helper` proves the sharp repaired statement of Claim 3.4 (`clm:coneLBhelper`) for all $d \ge 3$ (where Lemma 3.2, `lem:spherical-cap`, applies on $\mathbb{S}^{d-2}$).
  - The downstream headline theorems `lower_bound_cone` (Theorem 3.3, `thm:lower-bound-cone`, all $d \ge 2$, $0 < h \le \infty$, $n \ge 4$) and `lower_bound_nice_cone` / `lower_bound_nice_domains` (Theorem 1.3, `thm:lower-bound-nice-domains`, all $d \ge 2$, $n \ge 2$) hold unconditionally for all $d \ge 2$: our formalization proves them for $d \ge 3$ via the multi-copy truncated-cone construction (`cone_lb_helper`) and closes $d = 2$ (as well as $n \in \{2, 3\}$ in Theorem 1.3) via the embedded one-dimensional cone axis $[0, h_0] \times \{0\} \subseteq C_d^h$ and `segment_lower_bound_inner`.
