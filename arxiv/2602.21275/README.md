# On infinite sets with no $3$ on a line (`arXiv:2602.21275`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Moe Putterman,
Mehtaab Sawhney, and Gregory Valiant, *On infinite sets with no $3$ on a line* (`arXiv:2602.21275`),
proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Completeness

- **Formalized in full**: every formalizable result in the compiled source
  `main_single_clean3.tex`,
  including:
  - **Main Theorem (Theorem 1.1)**: existence of an infinite planar set
    $A \subseteq \mathbb{R}^2$ such that every $n$-point subset $P \subseteq A$ admits a subset
    $P' \subseteq P$ with $|P'| \ge n/2$ and no three collinear points, yet $A$ cannot be split
    into finitely many pieces with no three collinear points (proved in both finite-union and
    pairwise-disjoint partition forms).
  - **Claim (Claim 2.1)**: all five configurations of pair-points
    $P_{i,j} = (t_i + t_j,\, t_i^2 + t_i t_j + t_j^2)$, the bundled five-part claim, the complete
    triangle-only classification of collinear triples in $A$, and a rational sharpness witness showing
    algebraic independence cannot be weakened to mere injectivity.
  - **Greedy Construction (Footnote 1)**: countability of algebraic extensions and inductive
    existence of an infinite sequence $t : \mathbb{N} \to \mathbb{R}$ algebraically independent
    over $\mathbb{Z}$ and $\mathbb{Q}$.
  - **Finitary Quantitative Remark**: iterative $O(\log k)$ upper bound
    (`Nat.clog 2 (|S| + 1)` and `2 * log |S| / log 2`) for any finite set with the half-size
    no-three-collinear property, and quantitative $\Omega(\log k / \log \log k)$ lower bounds both
    on the triangular finite sets `finPairPointSet t N` ($N \ge 14$) and for **all** finite
    cardinalities $k \ge 91$ (in both cover and pairwise-disjoint `Finset` partition forms).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On infinite sets with no $3$ on a line*
- **Author(s)**: Moe Putterman, Mehtaab Sawhney, Gregory Valiant
- **Copyright / Dedication**: Public domain dedication under CC0 1.0 (no copyright asserted).
- **Source**: <https://arxiv.org/abs/2602.21275> (`arXiv:2602.21275v1`, `math.CO`, 2026-02-24;
  staged from `main_single_clean3.tex`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>, legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The underlying source work and this adapted formalization are
  provided "as is", without warranties of any kind (see Section 4(b) of CC0 1.0 at
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications & Adaptation Notice**: These Lean 4 modules
  ([`Papers/arxiv-2602.21275.lean`](Papers/arxiv_2602_21275/),
  [`Papers/arxiv-2602.21275/`](./)) and accompanying documentation (`README.md`) are
  an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors is implied.

## Modules

| Module | Lines | Mathematical Content |
| :--- | ---: | :--- |
| [`AlgebraicIndependence.lean`](Papers/arxiv_2602_21275/AlgebraicIndependence.lean) | 315 | $\mathbb{Z}/\mathbb{Q}$-algebraic independence equivalence, countability of polynomial relations, greedy infinite sequence $t : \mathbb{N} \to \mathbb{R}$, sum uniqueness |
| [`Collinearity.lean`](Papers/arxiv_2602_21275/Collinearity.lean) | 515 | `NoThreeCollinear` predicate and general-position bridge, $3 \times 3$ determinant criterion, `pairPoint`/`pairSym2`/`pairPointSet`/`finPairPointSet`, triangle collinearity |
| [`Classification.lean`](Papers/arxiv_2602_21275/Classification.lean) | 526 | Pair-point injectivity, infinitude, exact cardinality & monotonicity, bundled Claim 2.1, complete triangle-only classification, rational sharpness witness |
| [`MainTheorem.lean`](Papers/arxiv_2602_21275/MainTheorem.lean) | 477 | `HasHalfNoThreeCollinear`, max-cut bipartite half-size subset (Property 1), non-degenerate witnesses, multicolor triangle Ramsey non-partitionability (Property 2), Main Theorem (Theorem 1.1) |
| [`FinitaryBounds.lean`](Papers/arxiv_2602_21275/FinitaryBounds.lean) | 628 | Iterative $O(\log k)$ upper bound (`Nat.clog` and real `log`), Ramsey $\Omega(\log k / \log \log k)$ lower bounds for $N \ge 14$ and for all $k \ge 91$ (cover and disjoint partition forms) |
| [`../arxiv-2602.21275.lean`](Papers/arxiv_2602_21275/) | 128 | Top-level umbrella module re-exporting the formalization |

## Source Correspondence

| Source Location (`main_single_clean3.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Theorem 1.1 (lines 240–246) | `Papers.arxiv_2602_21275.exists_infinite_set_half_noThreeCollinear_not_finite_union`, `Papers.arxiv_2602_21275.exists_infinite_set_half_noThreeCollinear_not_finite_partition` |
| Section 1, Finitary Remark, $O(\log k)$ upper bound (line 249) | `Papers.arxiv_2602_21275.exists_partition_noThreeCollinear_card_le_clog`, `Papers.arxiv_2602_21275.exists_partition_noThreeCollinear_card_le_log` |
| Section 1, Finitary Remark, $\Omega(\log k / \log \log k)$ lower bound (line 249) | `Papers.arxiv_2602_21275.multicolorCliqueRamsey_const_three_le`, `Papers.arxiv_2602_21275.lt_multicolorCliqueRamsey_three_of_finPairPointSet_cover`, `Papers.arxiv_2602_21275.finPairPointSet_cover_log_div_log_log_le`, `Papers.arxiv_2602_21275.exists_finset_half_noThreeCollinear_omega_log_div_log_log`, `Papers.arxiv_2602_21275.exists_finset_card_eq_half_noThreeCollinear_omega_log_div_log_log`, `Papers.arxiv_2602_21275.exists_finset_card_eq_half_noThreeCollinear_partition_omega_log_div_log_log` |
| Section 2, Footnote 1 (line 259) | `Papers.arxiv_2602_21275.algebraicIndependent_int_iff_rat`, `Papers.arxiv_2602_21275.countable_mvPolynomial_snoc_zero`, `Papers.arxiv_2602_21275.countable_isAlgebraic_adjoin`, `Papers.arxiv_2602_21275.exists_snoc_int_of_finite`, `Papers.arxiv_2602_21275.exists_snoc_rat_of_finite`, `Papers.arxiv_2602_21275.exists_nat_real`, `Papers.arxiv_2602_21275.exists_int_nat_real` |
| Section 2, Pair-point set construction (line 259) | `Papers.arxiv_2602_21275.pairPoint`, `Papers.arxiv_2602_21275.pairSym2`, `Papers.arxiv_2602_21275.pairPointSet`, `Papers.arxiv_2602_21275.finPairPointSet`, `Papers.arxiv_2602_21275.pairPointSet_infinite`, `Papers.arxiv_2602_21275.card_finPairPointSet`, `Papers.arxiv_2602_21275.finPairPointSet_mono` |
| Section 2, Determinant collinearity criterion (lines 273–280) | `Papers.arxiv_2602_21275.collinearDetMatrix`, `Papers.arxiv_2602_21275.collinearDetMatrix_det_eq`, `Papers.arxiv_2602_21275.collinear_triple_iff_det_eq_zero` |
| Section 2, Claim 2.1 (lines 262–308) | `Papers.arxiv_2602_21275.collinear_pairPoint_triangle`, `Papers.arxiv_2602_21275.not_collinear_pairPoint_star`, `Papers.arxiv_2602_21275.not_collinear_pairPoint_path`, `Papers.arxiv_2602_21275.not_collinear_pairPoint_two_one`, `Papers.arxiv_2602_21275.not_collinear_pairPoint_matching`, `Papers.arxiv_2602_21275.claim_colinear`, `Papers.arxiv_2602_21275.collinear_pairSym2_triple_iff`, `Papers.arxiv_2602_21275.exists_triangle_of_collinear_pairSym2_triple`, `Papers.arxiv_2602_21275.collinear_pairPoint_rational_counterexample` |
| Section 2, Property 1 (line 310) | `Papers.arxiv_2602_21275.HasHalfNoThreeCollinear`, `Papers.arxiv_2602_21275.pairPointSet_half_noThreeCollinear`, `Papers.arxiv_2602_21275.finPairPointSet_hasHalfNoThreeCollinear`, `Papers.arxiv_2602_21275.exists_nondegenerate_hasHalfNoThreeCollinear`, `Papers.arxiv_2602_21275.exists_finset_card_eq_hasHalfNoThreeCollinear` |
| Section 2, Property 2 (line 312) | `Papers.arxiv_2602_21275.pairPointSet_not_finite_cover`, `Papers.arxiv_2602_21275.pairPointSet_not_finite_union`, `Papers.arxiv_2602_21275.pairPointSet_not_finite_partition` |

## Dependencies

Built on `Mathlib` together with reusable `PaperLib` modules:
- `PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits` (`SimpleGraph.exists_isBipartite_le_two_mul_card_edgeFinset_ge`, max-cut bipartite subgraph)
- `PaperLib.Combinatorics.Ramsey.DiagonalBounds` (`SimpleGraph.multicolorCliqueRamsey`, recurrence, and Ramsey threshold lemmas)
- `PaperLib.Geometry.Polygon.OrientedArea` (`Polygon.IsPlanarCollinear`, homogeneous $3 \times 3$ determinant characterization)
- `PaperLib.Topology.Dimension.GeneralPosition` (`EuclideanSpace.InGeneralPosition`)

## Verification

Verified in Lean 4 (`v4.36.0`) with zero warnings and zero `sorry`s via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system 'Papers.arxiv_2602_21275'`
