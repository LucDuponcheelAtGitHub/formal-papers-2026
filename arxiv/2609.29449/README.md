# Linear Crossing Families via Dual Levels (`arXiv:2609.29449`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Tim Gehrunger's paper *"Linear crossing families via dual levels"* (`arXiv:2609.29449`, [https://arxiv.org/abs/2609.29449](https://arxiv.org/abs/2609.29449)).

## Source & Attribution

- **Title**: *Linear crossing families via dual levels*
- **Author(s)**: Tim Gehrunger
- **Copyright**: Copyright © 2026 Tim Gehrunger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.29449 (`arXiv:2609.29449v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Proof Architecture

A *crossing family* on a planar point set $P \subset \mathbb{R}^2$ in general position (no three collinear) is a collection of segments joining points of $P$, with all endpoints pairwise distinct, such that every two segments intersect in their relative interiors. Gehrunger proves the long-standing Aronov--Erdős--Goddard--Kleitman--Klugerman--Pach--Sharir conjecture that every $n$-point set ($n \ge 2$) in general position in $\mathbb{R}^2$ contains a crossing family of size at least $cn$ for an absolute constant $c > 0$:

1. **Dual-level deletion bound** (`Papers/arxiv_2609_29449/Defs.lean`, `DualArrangement.lean`, `LevelMarking.lean`, `CrossingExtraction.lean`):
   Given two separated $m$-point sets $A, B \subset \mathbb{R}^2$ ($m \ge 1$, $\operatorname{conv}(A) \cap \operatorname{conv}(B) = \varnothing$) whose union is in general position, after a rigid motion and small general-position perturbation preserving all triple orientations, point-line duality $p = (p_x, p_y) \mapsto p^*(x) = p_x x - p_y$ sends $A$ to negative-slope red lines and $B$ to positive-slope blue lines. Partitioning the $m^2$ red--blue intersections into $2m - 1$ dual levels $L_k(x)$ and marking exiting red lines (resp. entering blue lines) at defective same-color intersections discards at most $2 T_k$ segments at level $k$, where $\sum_{k=1}^{2m-1} T_k = t(A, B)$ is the avoidance defect. The surviving clean intersections at each level form pairwise crossing segments with distinct endpoints, yielding a crossing family of size at least $(m^2 - 2 t(A, B)) / (2m - 1)$ (and hence $\ge m/4$ whenever $t(A, B) \le m^2 / 4$).

2. **Near-avoidance extraction** (`PaperLib.Combinatorics.GeometricGraph.DualTestSet`, `LowCrossingPartition`, `AvoidanceExtraction`):
   Combining weighted planar $(1/s)$-cuttings (`Convex.exists_weighted_planarLineCutting`) with multiplicative weight updates gives Matoušek's $O(\sqrt{r})$ low-crossing partition (`EuclideanGeometry.exists_lowCrossing_partition`) and the Pach--Rubin--Tardos near-avoidance extraction theorem (`SimpleGraph.exists_separated_avoidanceDefect_le_of_card_ge`), producing separated $m$-point subsets $A, B \subseteq P$ with $t(A, B) \le m^2 / 4$ and $m = \Omega(n)$.

3. **Main theorem and geometric applications** (`Papers/arxiv_2609_29449/MainTheorem.lean`, `PaperLib.Combinatorics.GeometricGraph.SpokeSet`):
   Deduces Theorem 1.1 (`main_theorem`), Corollary 2.3 (`plane_tree_partition_corollary`, answering Bose--Hurtado--Rivera-Campo--Wood Problem 16), Corollary 2.4 (`spanning_double_stars_corollary`, packing $\ge cn$ edge-disjoint plane spanning double stars of diameter $\le 3$), and the Section 2 spoke-set remark (`spoke_set_remark`, answering Bose--Hurtado--Rivera-Campo--Wood Problem 17 via Schnider's midpoint-rotation construction).

## Formalized Statements Mapping (`main.tex`)

| Source Label / Location | Description | Lean 4 Declaration |
| :--- | :--- | :--- |
|  (Thm 1.1) | Linear-size crossing family ($\ge cn$) for $n \ge 2$ general-position points | `Papers.arxiv_2609_29449.main_theorem` |
|  (Eq 1.2) | Avoidance defect $t(A, B)$ of separated sets $A, B$ | `Papers.arxiv_2609_29449.eq_defect` |
|  (Prop 1.3) | Partition into $2m - 1$ crossing families after $\le 2 t(A, B)$ deletions | `Papers.arxiv_2609_29449.prop_deletion` |
|  (Eq 1.4) | Crossing family size $\ge (m^2 - 2 t(A, B)) / (2m - 1)$ (and $\ge m/4$ for $t \le m^2/4$) | `Papers.arxiv_2609_29449.eq_bound`, `exists_crossingFamily_div_four_of_defect_le` |
|  (Lem 2.1) | Pach--Rubin--Tardos near-avoidance extraction in dense geometric graphs | `Papers.arxiv_2609_29449.prt_extraction` |
|  (Cor 2.2) | Separated $m$-point subsets with $t(A, B) \le \varepsilon m^2$ for $n \ge K \varepsilon^{-4} m$ | `Papers.arxiv_2609_29449.extraction_corollary` |
|  (Cor 2.3) | Edge partition of $K(P)$ into $\le (1 - \varepsilon) n$ plane trees | `Papers.arxiv_2609_29449.plane_tree_partition_corollary` |
|  (Cor 2.4) | Packing $\ge cn$ edge-disjoint plane spanning double stars of diameter $\le 3$ | `Papers.arxiv_2609_29449.spanning_double_stars_corollary` |
| Section 2 Remark (L244–246) | Spoke set of size $\ge cn$ via midpoint rotation (Schnider) | `Papers.arxiv_2609_29449.spoke_set_remark` |
|  (Lem 3.1) | Orientation sign tests for line-hull incidence and proper segment crossing | `Papers.arxiv_2609_29449.sideTest_convexHull`, `sideTest_crossing` |
|  (Lem 3.2) | Rigid motion and small perturbation preserving orientation signs and defect | `Papers.arxiv_2609_29449.exists_genericallyPrepared_perturbation` |
|  (Eq 3.3) | Vertical signed distance duality $z_y - (s z_x - h) = -(z^*(s) - h)$ | `Papers.arxiv_2609_29449.eq_side` |
|  (Lem 3.4) | Level-$k$ rank swap and red-enters / blue-leaves transition rule | `Papers.arxiv_2609_29449.sweep_rule`, `sweep_rule_rb` |
| ,  (Lem 3.5) | Correspondence between defects and defective same-color intersections; $\sum_k T_k = t(A, B)$ | `Papers.arxiv_2609_29449.defect_correspondence_red`, `defect_correspondence_blue`, `sum_defectCount` |
|  (Lem 4.1) | Red exit / blue entrance between opposite-color lines forces a mark | `Papers.arxiv_2609_29449.marked_of_red_exit_between`, `marked_of_blue_entrance_between`, `marked_of_transition_between` |
|  (Lem 4.2) | Level-$k$ incidence bound $d_k(\lambda) \le 1 + u_k(\lambda)$ | `Papers.arxiv_2609_29449.rbCount_le_one_add_markCount` |
|  (Lem 4.3) | At most $2 T_k$ red--blue level-$k$ intersections are non-clean | `Papers.arxiv_2609_29449.card_nonClean_le_two_mul_defectCount` |
| , ,  (Lem 5.1) | Relative vertical ordering of clean red--blue intersections at earlier/later events | `Papers.arxiv_2609_29449.clean_order` |
|  (Cor 5.4) | Clean red--blue intersections at level $k$ yield pairwise crossing segments | `Papers.arxiv_2609_29449.clean_segments_isCrossingFamily` |

## Building

```bash
lake build
```
