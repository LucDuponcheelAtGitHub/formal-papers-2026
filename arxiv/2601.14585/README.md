# Star Decompositions of a Cyclic Polygon (`arXiv:2601.14585`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tomoki Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585v1`).

## Source & Attribution

- **Title**: *Star Decompositions of a Cyclic Polygon*
- **Author(s)**: Tomoki Nakamigawa
- **Copyright**: Copyright © 2026 Tomoki Nakamigawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.14585 (`arXiv:2601.14585v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All compiled definitions, observations, claims, lemmas, propositions, theorems, remarks, and concrete examples in `scr2512.tex` are formalized inside `namespace Papers.arxiv_2601_14585` on `Circle` (with similarity normalization `Circle.fromSphere` from arbitrary planar circles `Metric.sphere c R` for `0 < R`).

Proposition `prop_k_triangulation` is proved directly and unconditionally under standard Lean axioms via an elementary crossing-free flip-invariance argument (showing every maximal star decomposition of $P_n^k$ avoids $(k + 1)$-crossings and therefore consists exclusively of $k$-stars), without introducing any external axioms.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2601_14585.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2601_14585/CircleGeometry.lean` | 2D signed determinants, inscribed angle theorem, chord crossings, circle similarity normalization |
| `Papers/arxiv_2601_14585/CyclicPolygon.lean` | `CyclicPolygon`, arc intervals, edge lengths, `k`-stars, pairwise common-point characterization, linkable pairs, angles, rotation number |
| `Papers/arxiv_2601_14585/StarDecomposition.lean` | `f_next` bijection, cycle/star decompositions, independence, Lemma `la_num_stars` |
| `Papers/arxiv_2601_14585/TwoStars.lean` | Mutually independent stars, linkable pairs between two stars, Observation `obs_linkable_observation` |
| `Papers/arxiv_2601_14585/LinkableCount.lean` | Lemma `la_linkable_pairs_of_two_stars` (odd number of linkable pairs between mutually independent stars) |
| `Papers/arxiv_2601_14585/PathSplitting.lean` | Directed paths and interior arcs inside a star polygon |
| `Papers/arxiv_2601_14585/StarSubdivision.lean` | Lemma `la_star_subdivision` and star-decomposition subdivision |
| `Papers/arxiv_2601_14585/NumDiagonals.lean` | Theorem `thm_num_diagonals` and maximality criteria |
| `Papers/arxiv_2601_14585/DiagonalFlip.lean` | Double stars and Lemma `la_diagonal_flip` |
| `Papers/arxiv_2601_14585/FindLinkablePair.lean` | Minimal edges, inductive Claim (`la_find_linkable_pair_claim`), and Lemma `la_find_linkable_pair` |
| `Papers/arxiv_2601_14585/FlipUniqueness.lean` | Theorem `thm_flip_uniqueness` |
| `Papers/arxiv_2601_14585/BorderStar.lean` | Border star `S^*(P, v)` and Proposition `prop_yield_border_star` |
| `Papers/arxiv_2601_14585/StarDecompConnectivity.lean` | Border-star removal/lifting and Theorem `thm_star_decomposition` |
| `Papers/arxiv_2601_14585/Examples.lean` | Section 3 remark (L648), Section 4.1 counterexample family (`noStarDecompPoly`), and convex-square non-vacuity witnesses |
| `Papers/arxiv_2601_14585/UniformPolygon.lean` | Uniform edge-length polygons $P_n^k$, $k$-star decompositions, crossings, and combinatorial invariants |
| `Papers/arxiv_2601_14585/UniformPolygonExistence.lean` | Inductive existence of $(k + 1)$-crossing-free maximal star decompositions of $P_n^k$ and regular realizations `regUniformPoly` |
| `Papers/arxiv_2601_14585/KTriangulation.lean` | Flip preservation of $(k + 1)$-crossing-freeness, Proposition `prop_k_triangulation`, and non-vacuity witnesses |

## Paper-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2601_14585.CyclicPolygon`.

| Paper Item | Source Location (`scr2512.tex`) | Lean Declaration | Module |
|---|---|---|---|
| Star characterization (pairwise common point) | Section 1, L126 | `isStar_iff_forall_edgesSharePoint` | `CyclicPolygon.lean` |
| Theorem 1 (`thm_flip_uniqueness`) | Section 1, L194–197 | `thm_flip_uniqueness` | `FlipUniqueness.lean` |
| Theorem 2 (`thm_star_decomposition`) | Section 1, L201–204 | `thm_star_decomposition` | `StarDecompConnectivity.lean` |
| Lemma 3 (`la_num_stars`) | Section 1, L212–215 | `la_num_stars` | `StarDecomposition.lean` |
| Theorem 4 (`thm_num_diagonals`) | Section 1, L226–230 | `thm_num_diagonals` | `NumDiagonals.lean` |
| Observation 5 (`obs_linkable_observation`) | Section 2, L250–259 | `obs_linkable_observation` | `TwoStars.lean` |
| Lemma 6 (`la_linkable_pairs_of_two_stars`) | Section 2, L270–274 | `la_linkable_pairs_of_two_stars` | `LinkableCount.lean` |
| Lemma 7 (`la_star_subdivision`) | Section 2, L358–361 | `la_star_subdivision` | `StarSubdivision.lean` |
| Lemma 8 (`la_diagonal_flip`) | Section 2, L438–441 | `la_diagonal_flip` | `DiagonalFlip.lean` |
| Proposition 9 (`prop_yield_border_star`) | Section 3, L516–520 | `prop_yield_border_star` | `BorderStar.lean` |
| Lemma 10 (`la_find_linkable_pair`) | Section 3, L524–528 | `la_find_linkable_pair` | `FindLinkablePair.lean` |
| Claim in Lemma 10 | Section 3, L550–551 | `la_find_linkable_pair_claim` | `FindLinkablePair.lean` |
| Proposition 11 (`prop_k_triangulation`) | Section 3, L643–646 | `prop_k_triangulation` | `KTriangulation.lean` |
| Section 3 remark (`fig_diagonal_flip`) | Section 3, L648 | `exists_doubleStar_two_kStars_flip_ne_k` | `Examples.lean` |
| Section 4.1 example (`fig_example_no_star_decomposition`) | Section 4.1, L654–665 | `noStarDecompPoly`, `noStarDecompPoly_not_admits_starDecomp` | `Examples.lean` |
| Non-vacuity witnesses | — | `exists_nontrivial_maximalStarDecomp`, `exists_kStarDecomp_regUniformPoly`, `exists_twoStarDecomp_regOctagon` | `Examples.lean`, `KTriangulation.lean` |

## Formalization Notes

- **Lemma 7 (`la_star_subdivision`)**: In `Papers/arxiv_2601_14585/StarSubdivision.lean`, `la_star_subdivision` explicitly takes the hypothesis `MutuallyIndependent S₁ S₂`—which is implicit from the Section 2 star-decomposition context and used in the paper's proof via Lemma 6 (`la_linkable_pairs_of_two_stars`)—and correspondingly concludes `MutuallyIndependent S₁' S₂'` for the resulting pair of stars.
