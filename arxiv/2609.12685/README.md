# Self-dual sets up to a translation: a negative answer to Milman's question

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alex Segal, *Self-dual sets up to a translation: a negative answer to
Milman's question* (`arXiv:2609.12685v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Self-dual sets up to a translation: a negative answer to Milman's question*
- **Author(s)**: Alex Segal
- **Copyright**: Copyright © 2026 Alex Segal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.12685 (`arXiv:2609.12685v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, and theorems in
`duality_rigidity.tex` (`arXiv:2609.12685v1`, submitted
2026-09-11), proved unconditionally under standard Lean axioms:

- **Polytope rigidity (`Papers.arxiv_2609_12685.Polytopes`)**: if $K, T \subset \mathbb{R}^n$
  are convex polytopes containing $0$ in their interiors and $K + T = K^\circ + T^\circ$, then
  $K = T^\circ$.
- **Self-dual bodies up to translation (`Papers.arxiv_2609_12685.CircleOrbit`,
  `PlanarPolygon`, `PlanarConstruction`, `Revolution`, `Counterexample`)**: for every $n \ge 2$
  and every nonzero vector $s \in \mathbb{R}^n$, there exist distinct compact convex bodies
  $K_1, K_2 \subset \mathbb{R}^n$ containing $0$ in their interiors with $K_i^\circ = K_i - s$,
  constructed by revolving two distinct infinite inscribed polygons $K_1, K_{\sqrt{\lambda}}$ in
  $\mathbb{R}^2$. Setting $K = K_1$ and $T = K_2^\circ$ gives $K \ne T^\circ$ with
  $K + T = K^\circ + T^\circ$.
- **Dual-sum counterexample (`Papers.arxiv_2609_12685.EllipsoidShift`)**: for every $n \ge 2$,
  taking the shifted Euclidean ball $K = \{x \in \mathbb{R}^n : \langle x, x - a \rangle \le 1\}$
  ($a \ne 0$) and $T = K^\circ + a$ gives $K + K^\circ = T + T^\circ$ with $K \ne T$ and
  $K \ne T^\circ$.

## Module & Theorem Map

| Source reference | Module | Primary declarations |
|:--- |:--- |:--- |
| Section 2, Lemma 6 | `Papers.arxiv_2609_12685.Polytopes` | `radialDiffFun`, `IsSupportPoint`, `radialDiffFun_le_radial_dir_of_isSupportPoint` |
| Section 2, Lemma 7 | `Papers.arxiv_2609_12685.Polytopes` | `supportFun_sub_lt_zero_and_radialDiffFun_lt_of_pos`, `supportFun_sub_pos_and_radialDiffFun_lt_of_neg` |
| Theorem 1 | `Papers.arxiv_2609_12685.Polytopes` | `eq_polarBody_of_add_eq_add_polarBody` |
| Subsection 3.1, Eqs. (4)–(10) | `Papers.arxiv_2609_12685.CircleOrbit` | `inner_sub_self_eq_one_iff_norm_sub_half_sq`, `circleParam`, `dualParam`, `inner_dualParam_circleParam_some_some`, `orbitParamSet`, `isCompact_image_circleParam_orbitParamSet` |
| Subsection 3.1, Lemma 8 | `Papers.arxiv_2609_12685.PlanarPolygon` | `infPolygonBody`, `zero_mem_interior_infPolygonBody`, `inner_dualParam_circleParam_le_one`, `inner_dualParam_some_circleParam_lt_one_of_ne`, `segment_subset_infPolygonBody_inter_inner_dualParam_eq_one` |
| Subsection 3.1, Proposition 9 & Proposition 10 | `Papers.arxiv_2609_12685.PlanarConstruction` | `coe_infPolygonBody_eq_iInter_halfspace`, `polarBody_infPolygonBody_eq` |
| Subsection 3.2 | `Papers.arxiv_2609_12685.PlanarConstruction` | `infPolygonBody_one_ne_sqrt_multiplier`, `exists_ne_convexBody_polarBody_eq_vadd_finTwo` |
| Subsection 3.3, Lemma 11 | `Papers.arxiv_2609_12685.Revolution` | `IsAxisSymmetric2`, `revolutionBody`, `polarBody_revolutionBody_eq`, `revolutionBody_vadd_axis`, `revolutionBody_injective_of_axisSymm`, `exists_ne_convexBody_polarBody_eq_vadd_of_planar` |
| Theorem 2 & Corollary (Section 1) | `Papers.arxiv_2609_12685.Counterexample` | `exists_ne_convexBody_polarBody_eq_vadd`, `exists_ne_polarBody_add_eq_add_polarBody` |
| Theorem 4 & Section 4 | `Papers.arxiv_2609_12685.EllipsoidShift` | `shiftedBallBody`, `gauge_shiftedBallBody_eq`, `polarBody_vadd_polarBody_shiftedBallBody_eq`, `shiftedBallBody_add_polarBody_eq`, `exists_ne_convexBody_add_polarBody_eq` |
