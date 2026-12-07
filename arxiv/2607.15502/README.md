# Sharp Bounds for Discrete Cube Skeletons (`arXiv:2607.15502v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dean Menezes, *Sharp Bounds for Discrete Cube Skeletons*
(`arXiv:2607.15502v2`).

## Source & Attribution

- **Title**: *Sharp Bounds for Discrete Cube Skeletons*
- **Author(s)**: Dean Menezes
- **Copyright**: Copyright © 2026 Dean Menezes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15502 (`arXiv:2607.15502v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, and theorems of `arXiv:2607.15502v2`
are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external megatheorem axioms or unproved hypotheses:

- **Discrete cube skeletons and extremal carrier size (Section 1)**: for $0 \le k < n$,
  $x \in \mathbb{Z}^n$, and $r \in \mathbb{N}_{\ge 1}$, `discreteCubeSkeleton k x r` models the
  filled axis-parallel discrete $k$-skeleton $\mathcal{S}_k(x, r)$, recovering the cube vertex set
  at $k = 0$, the discrete cube boundary at $k = n - 1$, and exact cardinality
  $|\mathcal{S}_1((a, b), r)| = 8r$ in the plane. The extremal function `minSkeletonCard n k N`
  models $F_{n,k}(N)$, the least cardinality of a finite carrier $B \subset \mathbb{Z}^n$ containing
  $\mathcal{S}_k(x, r_x)$ for an $N$-element center set $S \subset \mathbb{Z}^n$ with positive
  integral radii $r_x \ge 1$.
- **Entropy, axial midpoints, and cube-vertex completion (Section 2)**:
  `uniform_cover_shannonEntropyRVReal_le` proves the labelled uniform-cover form of Shearer's
  inequality (`lem:shearer`, building on `PaperLib.InformationTheory.Entropy.Polymatroid`),
  `sqrt_two_mul_card_rpow_le_of_axial_midpoints` proves the axial midpoint bound
  $|C| \ge \sqrt{2}\,|T|^{(2n-1)/(2n)}$ (`lem:axial`), and
  `sqrt_two_mul_card_rpow_le_of_cubeVertices` deduces the centered cube-vertex bound
  (`lem:vertices`).
- **Fixed-coordinate tuple estimate (Section 3)**: `two_rpow_mul_card_rpow_le_of_cofactors` proves
  the ordered projection bound $|A| \ge 2^{\ell/(2n)} |T|^{\ell(2n-1)/(2n^2)}$ for $1 \le \ell \le n$
  (`lem:fixed`).
- **Endpoint lower bound via local–global strong induction (Section 4)**:
  `exists_pos_const_skeleton_card_lower` and `exists_pos_const_minSkeletonCard_lower` establish
  $|B| \ge c_{n,k} |S|^{1-(n-k)/(2n^2)}$ (`prop:lower`) by balancing disjoint parallel $k$-faces at
  large radii against $3^n$-bounded overlap across $\lceil a N^{1/n}\rceil$-lattice cells at small
  radii.
- **Digit construction, sharp upper bound, and main endpoint theorems (Sections 1 & 5)**:
  `digitSet`, `card_digitSet_le_sub_pow`, `exists_radius_mem_digitSet`, and
  `exists_digit_set_bound` construct the base-$h$ zero-digit set $D_h \subset \mathbb{Z}$ of size
  $O_n(h^{2n-1})$ (`lem:digits`); `upperSkeletonCarrier` and `exists_pos_const_minSkeletonCard_upper`
  prove $F_{n,k}(N) \le C_{n,k} N^{1-(n-k)/(2n^2)}$ (`prop:upper`); and
  `endpoint_skeleton_card_bounds`, `planar_square_boundary_lower`, and
  `planar_square_boundary_exponent_sharp` establish the two-sided endpoint bound (`thm:main`) and
  the sharp planar square-boundary exponent $7/8$ noted in Section 1.

## Module Map

| Source section | Lean module | Principal declarations |
|:--- |:--- |:--- |
| Section 1 ($\mathcal{S}_k(x, r)$, $F_{n,k}(N)$, planar square boundary) & Section 4 (exponents $\gamma, \beta$) | `Papers/arxiv_2607_15502/Defs.lean` | `discreteCubeSkeleton`, `card_discreteCubeSkeleton_two_one`, `minSkeletonCard`, `vertexExponent`, `cofactorExponent`, `skeletonExponent`, `skeletonExponent_eq_cofactorExponent_add` |
| Sections 2–3 (`lem:shearer`, `lem:axial`, `lem:vertices`, `lem:fixed`) | `Papers/arxiv_2607_15502/CofactorEstimate.lean` | `coordProj`, `cubeVertices`, `uniform_cover_shannonEntropyRVReal_le`, `sqrt_two_mul_card_rpow_le_of_axial_midpoints`, `sqrt_two_mul_card_rpow_le_of_cubeVertices`, `two_rpow_mul_card_rpow_le_of_cofactors` |
| Section 4 (`prop:lower`) | `Papers/arxiv_2607_15502/LowerBound.lean` | `exists_pos_const_skeleton_card_lower`, `exists_pos_const_skeleton_card_lower_exists_radius`, `exists_pos_const_minSkeletonCard_lower` |
| Section 5 (`lem:digits`) | `Papers/arxiv_2607_15502/DigitSet.lean` | `digitSet`, `card_digitSet_le_sub_pow`, `card_digitSet_le_mul_pow`, `exists_radius_mem_digitSet`, `exists_digit_set_bound` |
| Section 5 (`prop:upper`) | `Papers/arxiv_2607_15502/UpperBound.lean` | `upperSkeletonCarrier`, `discreteCubeSkeleton_subset_upperSkeletonCarrier`, `card_upperSkeletonCarrier_le`, `exists_pos_const_minSkeletonCard_upper` |
| Section 1 (`thm:main` and planar square boundary) & Section 5 proof of `thm:main` | `Papers/arxiv_2607_15502/EndpointBounds.lean` | `endpoint_skeleton_card_bounds`, `skeleton_exponent_sharp`, `planar_square_boundary_lower`, `planar_square_boundary_upper`, `planar_square_boundary_exponent_sharp` |
| Paper umbrella | `Papers/arxiv_2607_15502.lean` | Re-exports all modules of `Papers.arxiv_2607_15502` |
