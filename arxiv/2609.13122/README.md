# Formalization of `arXiv:2609.13122`: *A base-$8$ upper bound for planar peeling sequences*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A base-$8$ upper bound for planar peeling sequences*
- **Author(s)**: André Hisatsuga, Griffin Johnston, Rafael Miyazaki
- **Copyright**: Copyright © 2026 André Hisatsuga, Griffin Johnston, Rafael Miyazaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.13122 (`arXiv:2609.13122v1`); arXiv math.CO (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the compiled mathematical results of `PeelingBase8UpperBound.tex` (`arXiv:2609.13122`) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Shared `PaperLib` foundations** (used directly in signatures and proofs):
  - `PaperLib.Combinatorics.SimpleGraph.WeightedTreeKraft`: multiplicative walk edge products, rooted leaf sets, path weights, weighted Kraft inequality (`SimpleGraph.IsTree.sum_leavesFinset_pathWeight_le_one`), height-graded unique-parent tree criterion, and finite prefix-tree Kraft inequality (`SimpleGraph.sum_leavesFinset_prefixTreeGraph_letter_le_one`).
  - `PaperLib.Geometry.Peeling.Basic` (building on `PaperLib.Geometry.OrderType.Defs`): convex-hull peeling sequences (`Convex.IsPeelingSeq`), peeling numbers $\pi(P)$ (`Convex.peelingNumber`), general-position planar minimum peeling number $g_d(n)$ (`EuclideanSpace.minPeelingNumber`), and the Dumitrescu–Tóth partition upper bound (`Convex.peelingNumber_partition_le_multinomial`, `Convex.peelingNumber_partition_le_pow`).
- **Paper-specific constructions & theorems (`Papers/arxiv_2609_13122/`)**:
  - Section 1: formalizes the weighted Kraft inequality, the Dumitrescu–Tóth partition bound, and proves $g(n) \le (8 + o(1))^n$ both in little-$o$ form (`minPeelingNumber_two_le_eight_add_littleO`) and eventual $(8 + \delta)^n$ form (`eventually_minPeelingNumber_two_le_eight_add_eps`).
  - Section 2: constructs the recursive planar point sets $S_n$ (`flatSet n`), three top-level blocks $B_1, B_2, B_3$ (`blockSet n i`), general position (`isInGeneralPositionSet_flatSet`), outer-to-inner Euclidean norm monotonicity (`pairwise_norm_gt_blockOuterList`), one-sided truncations $S_n^-[a], S_n^+[a], h(n, a)$, Property `(P1)` (`extremePoints_convexHull_of_three_active_blocks`), and Property `(P2)` (`leftTrunc_large_decomposition`, `rightTrunc_large_decomposition`).
  - Section 3 (`\label{sec:counting}`, `\eqref{eqn:weighting}`, `\eqref{eq: stopping_time_structure}`): constructs defended-prefix trees $T(n, a, L)$, red/blue edge weights, the weighted Kraft leaf sum bound (`sum_defendedPrefixLeavesOf_leafWeight_le_one`), unique stopping-time prefix extraction (`exists_unique_stopping_prefix`), the subexponential multiplier $M(n) = 12^{2^{\lceil\log_3 n\rceil + 1} - 1} = e^{o(n)}$ (`subexpFactor`), the stopping-time leaf sum bound (`peelingNumber_leftTrunc_le_sum_leaves`), and Lemma 3.1 (`truncPeelingMax_le_subexpFactor`, `exists_subexponential_truncPeelingMax_bound`).
- **Remarks outside deductive scope**: Section 4 ("Concluding remarks") sketches a heuristic extension to higher dimensions $d \ge 3$ explicitly omitting details and stating no formal lemma or theorem; it lies outside the formalized theorem claims.

## Module Mapping

| Source location (`PeelingBase8UpperBound.tex`) | Mathematical content | Lean module |
|:--- |:--- |:--- |
| §1.1 | Weighted Kraft inequality & finite prefix trees | `PaperLib.Combinatorics.SimpleGraph.WeightedTreeKraft` |
| §1.1 | Peeling sequences, $\pi(P)$, $g_d(n)$, Dumitrescu–Tóth partition bound | `PaperLib.Geometry.Peeling.Basic` |
| §2 | Ray directions, flattening/thinning equivalences, $S_n$, $B_i$, $S_n^\pm[a]$, $h(n, a)$ | [`Defs.lean`](Papers/arxiv_2609_13122/Defs.lean) |
| §2 | General position of $S_n$ & truncations, outer-to-inner order, Property `(P1)` | [`GeneralPosition.lean`](Papers/arxiv_2609_13122/GeneralPosition.lean) |
| §2–3 | Base $n \le 3$ bounds, block $x$-concatenation, Property `(P2)`, simplified words | [`Truncation.lean`](Papers/arxiv_2609_13122/Truncation.lean) |
| §3 (`\label{fig:T713}`, `\eqref{eqn:weighting}`) | Defended-prefix trees $T(n, a, L)$, leaf weights $\rho(\ell)$, weighted Kraft bound, stopping prefixes | [`PrefixTree.lean`](Papers/arxiv_2609_13122/PrefixTree.lean) |
| §3 (`\label{lemma:recursive}`, `\eqref{eq:M(n)_property}`, `\eqref{eq: uniform_bounding}`) | Subexponential factor $M(n)$, $\log M(n) = o(n)$, dyadic inequalities, $(8+o(1))^n$ extraction | [`SubexponentialFactor.lean`](Papers/arxiv_2609_13122/SubexponentialFactor.lean) |
| §3 & §1 (`\eqref{eq: stopping_time_structure}`) | Stopping-time decomposition, Lemma 3.1, and Theorem 1.1 ($g_2(n) \le (8 + o(1))^n$) | [`UpperBound.lean`](Papers/arxiv_2609_13122/UpperBound.lean) |
| Umbrella re-export | Re-exports all six paper modules under `namespace Papers.arxiv_2609_13122` | [`Papers/arxiv_2609_13122.lean`](Papers/arxiv_2609_13122/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_13122'
lake exe module-system 'Papers.arxiv_2609_13122'
```
