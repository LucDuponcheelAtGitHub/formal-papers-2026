# Characterization of Bichromatic Maximum-Sum Matchings of Points and Matching Equilibrium

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint:

> Oscar Chacón-Rivera, *Characterization of bichromatic maximum-sum matchings of points and matching equilibrium*, `arXiv:2607.10070` (2026-07-11).

All definitions, lemmas, theorems, corollaries, and geometric remarks from the compiled LaTeX source (`main.tex`, `arXiv:2607.10070`) are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external pillar axioms, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Characterization of bichromatic maximum-sum matchings of points and matching equilibrium* (indexed in source license metadata as *Characterization and equilibrium of bichromatic max-sum matchings*)
- **Author(s)**: Oscar Chacón-Rivera (Pontificia Universidad Católica de Chile, Facultad de Matemáticas)
- **Copyright**: Copyright © 2026 Oscar Chacón-Rivera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10070 (`arXiv:2607.10070v1`, `arXiv math.CO`, 2026-07-11)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the licensed material is provided as-is without warranties of any kind (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2607_10070.lean` and `Papers/arxiv_2607_10070/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Overview

Let $R = \{a_1, \dots, a_n\}$ and $B = \{b_1, \dots, b_n\}$ be two finite families of planar points paired by a matching $M = \{(a_i, b_i) : 1 \le i \le n\}$, and let $d$ be a weight function or an admissible planar semimetric (continuous, nonnegative, vanishing on the diagonal, symmetric, with path-connected nonempty distance-difference level sets $\{z \in \mathbb{R}^2 : d(p, z) - d(q, z) = t\}$ for $p \neq q$). All paper-specific declarations live in `namespace Papers.arxiv_2607_10070` on `EuclideanSpace ℝ (Fin 2)` and `Equiv.Perm (Fin n)`.

1. **Core definitions, strips, and planar semimetrics** (`Defs.lean`): defines planar semimetrics (`IsPlaneSemimetric`, `HasPathConnectedLevelSets`, `IsAdmissiblePlaneSemimetric`), squared Euclidean distance (`sqDist`), matching weight (`matchingWeight`), max-sum, $2$-local max-sum, and balanced matchings (`IsMaxSumMatching`, `IsTwoLocalMaxSum`, `IsBalancedMatching`), distance-difference regions (`HSet`, `hSet`, `SSet`) with the $2$-local nonemptiness property (`nonempty_SSet_of_isTwoLocalMaxSum`), directed red cycles and their gains (`cycleNext`, `cycleGain`, `cyclePerm`, `matchingWeight_cyclePerm_sub`), distance matrices (`distMatrix`), distance-difference functions (`redDiffFun`, `blueDiffFun`), and vector-difference spans (`diffSpan`).
2. **Planar level sets and Euclidean technical lemmas** (`PlaneLevelSets.lean`): verifies `HasPathConnectedLevelSets` and `IsAdmissiblePlaneSemimetric` for both `sqDist` and Euclidean `dist`, bounds the intersection of two Euclidean distance-difference level sets with noncollinear foci (`ncard_inter_dist_diff_levelSet_le_two`), and establishes the three-point line-intersection trichotomy (`line_inter_dist_diff_levelSet_trichotomy`: perpendicular bisector at $\lambda = 0$ or exterior ray along $\mathrm{line}(u, v)$ at $|\lambda| = \|u - v\|$).
3. **Cycle-gain and $H$-set characterizations of max-sum matchings** (`CycleGain.lean`): proves the algebraic cycle-gain characterization (`isMaxSumMatching_iff_forall_cycleGain_le_zero`) via `Equiv.Perm.cycle_induction_on`, the cyclic `HSet` intersection sufficient condition (`isMaxSumMatching_of_forall_cycle_HSet_inter_nonempty`), the $3$-point five-intersection characterization (`isMaxSumMatching_three_iff_five_intersections_of_continuous` and `isMaxSumMatching_three_iff_five_intersections`), and the local $3$-point triangular `HSet` intersection lemma (`nonempty_three_HSet_inter_of_isMaxSumMatching`).
4. **General and squared Euclidean matching equilibrium** (`Equilibrium.lean`): characterizes balanced matchings via vanishing cycle gains (`isBalancedMatching_iff_forall_cycleGain_eq_zero`), vanishing $2 \times 2$ alternating distance-matrix differences and additive matrix decomposition (`isBalancedMatching_tfae_distMatrix`), and constant distance-difference level sets (`isBalancedMatching_iff_forall_redDiffFun_const`, `isBalancedMatching_iff_forall_blueDiffFun_const`, `mem_SSet_of_isBalancedMatching`); specializes to squared Euclidean distance to prove orthogonality of `diffSpan a` and `diffSpan b` (`isBalancedMatching_sqDist_iff_isOrtho`) and the three collapse/collinearity consequences (`all_blue_eq_of_not_collinear_red_sqDist`, `all_red_eq_of_not_collinear_blue_sqDist`, `collinear_and_isOrtho_of_nontrivial_sqDist`, `isBalancedMatching_sqDist_iff_collinear_and_isOrtho_of_nontrivial`).
5. **Euclidean equilibrium and concrete witnesses** (`EuclideanEquilibrium.lean`): formalizes single-location collapse (`isBalancedMatching_dist_of_subsingleton_red`, `isBalancedMatching_dist_of_subsingleton_blue`), two-location level-set equilibrium (`isBalancedMatching_dist_iff_blue_mem_levelSet_of_two_red`, `isBalancedMatching_dist_iff_red_mem_levelSet_of_two_blue`), and the main collinear linear-separation classification for $\ge 3$ distinct red and blue locations in both affine-coordinate and disjoint-convex-hull-interiors forms (`isBalancedMatching_dist_iff_collinear_linearlySeparated`, `isBalancedMatching_dist_iff_collinear_disjoint_convexHull_interiors`), together with concrete equilibrium and non-equilibrium witnesses.

## Section-to-Module Mapping

| Paper section (`arXiv:2607.10070`) | Source items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 (`subsec:bic-1`) | Properties P1–P4, $H$-sets, $h$-sets, $S(a_i,a_j)$, 2-local remark | `Papers/arxiv_2607_10070/Defs.lean`, `PlaneLevelSets.lean` | `IsPlaneSemimetric`, `HasPathConnectedLevelSets`, `HSet`, `hSet`, `SSet`, `nonempty_SSet_of_isTwoLocalMaxSum`, `isAdmissiblePlaneSemimetric_dist`, `isAdmissiblePlaneSemimetric_sqDist` |
| Section 2.1 (`subsec:bic-1`) | 3-point characterization (`thm:3-characterization`) & local lemma (`lem:3-local-H-intersection`) | `Papers/arxiv_2607_10070/CycleGain.lean` | `isMaxSumMatching_three_iff_five_intersections`, `nonempty_three_HSet_inter_of_isMaxSumMatching` |
| Section 2.1 (`subsec:bic-1`) | Cycle gains, algebraic characterization (`thm:algebraic-cycle-characterization`), cyclic intersection (`lem:H-intersection-max-sum`) | `Papers/arxiv_2607_10070/Defs.lean`, `CycleGain.lean` | `cycleGain`, `isMaxSumMatching_iff_forall_cycleGain_le_zero`, `isMaxSumMatching_of_forall_cycle_HSet_inter_nonempty` |
| Section 2.2 (`subsec:bic-2`) | Equilibrium via cycles (`thm:balance-cycle-characterization`), distance matrix (`thm:balance-distance-matrix-characterization`), level sets (`thm:balance-level-set-characterization`), boundary remark | `Papers/arxiv_2607_10070/Equilibrium.lean` | `isBalancedMatching_iff_forall_cycleGain_eq_zero`, `isBalancedMatching_tfae_distMatrix`, `isBalancedMatching_iff_forall_redDiffFun_const`, `isBalancedMatching_iff_forall_blueDiffFun_const`, `mem_SSet_of_isBalancedMatching` |
| Section 2.2.1 (`subsubsec:bic-2-1`) | Squared Euclidean orthogonality (`cor:balance-euclidean-squared`) & collapse/collinearity consequences (1)–(3) | `Papers/arxiv_2607_10070/Equilibrium.lean` | `isBalancedMatching_sqDist_iff_isOrtho`, `all_blue_eq_of_not_collinear_red_sqDist`, `all_red_eq_of_not_collinear_blue_sqDist`, `collinear_and_isOrtho_of_nontrivial_sqDist` |
| Section 2.2.2 (`subsubsec:bic-2-2`) | Single/two-location remarks, technical lemmas (`lem:tech-1`, `lem:tech-2`), Euclidean equilibrium (`thm:balance-euclidean-3`) | `Papers/arxiv_2607_10070/PlaneLevelSets.lean`, `EuclideanEquilibrium.lean` | `ncard_inter_dist_diff_levelSet_le_two`, `line_inter_dist_diff_levelSet_trichotomy`, `isBalancedMatching_dist_iff_collinear_linearlySeparated`, `isBalancedMatching_dist_iff_collinear_disjoint_convexHull_interiors` |

## Verification

From the repository root, build and check the umbrella module and its axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_10070'
```
