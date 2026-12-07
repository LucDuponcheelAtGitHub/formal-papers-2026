# A Centerpoint Theorem for Three Planar Convex Bodies (`arXiv:2609.32953`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Hongyu Cheng, Amitabh Basu
- **Title**: *A centerpoint theorem for three planar convex bodies*
- **Preprint**: https://arxiv.org/abs/2609.32953v1 (`arXiv:2609.32953v1`)

## Mathematical Summary

For planar convex bodies $A_0, A_1, A_2 \subseteq \mathbb{R}^2$ normalized by
$|A_0| + |A_1| + |A_2| = 1$ and satisfying the midpoint inclusion
$\frac{1}{2}(A_0 + A_2) \subseteq A_1$, the three-slice union
$S = \bigcup_{i=0}^2 (\{i\} \times A_i) \subseteq \mathbb{R}^3$ contains a point whose halfspace
depth $h_S(y) = \inf_{H \ni y} \mu(S \cap H)$ over closed halfspaces $H \subseteq \mathbb{R}^3$
is at least $2/9$. Consequently, every compact convex set $C \subseteq \mathbb{R}^3$ whose planar
slices $C \cap (\{z\} \times \mathbb{R}^2)$ have positive area for exactly three integers
$z \in \mathbb{Z}$ contains a point $y \in C \cap (\mathbb{Z} \times \mathbb{R}^2)$ such that every
closed halfspace $H \ni y$ captures at least $\frac{2}{9}\mu(C)$, establishing the three-slice case
of Oertel's mixed-integer centerpoint conjecture in $\mathbb{Z} \times \mathbb{R}^2$ with the sharp
constant $2/9$.

## Module & Declaration Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2609_32953` and are
re-exported by `Papers/arxiv-2609.32953.lean`:

| Module | Source Location | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2609.32953/Defs.lean` | §1 (pp. 1–2) | `sliceEmbed`, `sliceFiber`, `threeSliceSet`, `IsClosedHalfspace`, `IsOpenHalfspace`, `mixedIntVolumeENN`, `mixedIntVolume`, `sliceMass`, `halfspaceDepth` |
| `Papers/arxiv-2609.32953/CoveringLemma.lean` | §2, Lemma 1 | `covering_lemma_set`, `covering_lemma` |
| `Papers/arxiv-2609.32953/MainTheorem.lean` | §1, Theorem 1 & §3 | `threeSlice_centerpoint`, `threeSlice_mixedInt_centerpoint`, `threeSlice_witness` |
| `Papers/arxiv-2609.32953/Sharpness.lean` | §1 (p. 2, sharpness) | `threeSlice_sharpness`, `threeSlice_mixedInt_sharpness` |

Reusable convex-geometry prerequisites proved in `PaperLib/`:

- `PaperLib/Geometry/Convex/TsintsifasAlgebra.lean`: six-parameter cyclic convexity rational
  inequality (`Convex.tsintsifas_algebra_denom_pos`, `Convex.tsintsifas_algebra_ineq`,
  `Convex.tsintsifas_algebra_eq_witness`).
- `PaperLib/Geometry/Convex/Tsintsifas.lean`: Tsintsifas's 1985 sector-area ratio theorem
  $\sum_{j=0}^2 |A \cap N_j| / |A \cap P_j| \ge 3/2$ for planar convex bodies divided by three
  concurrent lines (`Convex.singleSector`, `Convex.doubleSector`, `Convex.tsintsifas_sector_ratio_sum`,
  `ConvexBody.tsintsifas_sector_ratio_sum`, `Convex.tsintsifas_sector_ratio_sum_symm`,
  `Convex.tsintsifas_threeLines_ratio_sum`, `Convex.tsintsifas_witness_triangle_eq`,
  `Convex.tsintsifas_witness_unitBall`).

## Scope

Every definition, lemma, theorem, and sharpness construction in the compiled manuscript is proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical
upstream carriers `ConvexBody (EuclideanSpace ℝ (Fin 2))`, `EuclideanSpace ℝ (Fin 3)`,
`TauCeti.euclideanHalfSpaceBoundaryNormalEquiv 2`, Helly's theorem (`Convex.helly_theorem'`),
Grünbaum's centroid inequality (`Convex.grunbaum_halfspace_volume`), and the Brunn–Minkowski
inequality (`TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le`). No external megatheorems
or conditional conjecture hypotheses are used. See `## Formalization Notes` for source
formalization notes (`None.`).

## Formalization Notes

- **Paper**: Hongyu Cheng, Amitabh Basu, *"A centerpoint theorem for three planar convex bodies"*, `arXiv:2609.32953`.

None.

## Source & Attribution

- **Title**: *A centerpoint theorem for three planar convex bodies*
- **Author(s)**: Hongyu Cheng, Amitabh Basu
- **Copyright**: Copyright © 2026 Hongyu Cheng, Amitabh Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32953v1 (`arXiv:2609.32953v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
