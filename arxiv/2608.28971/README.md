# Calculus of the Facial Distance (`arXiv:2608.28971v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Calculus of the Facial Distance* by Javier Peña and Elias Wirth
(`arXiv:2608.28971v1`, 2026), carried out under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled preprint *Calculus of the Facial Distance* by Javier Peña
and Elias Wirth (`arXiv:2608.28971v1`, 2026).

### 1. Translation-invariant offset in the exposing gap (`Section 4`, lines 313–317 & Theorem 4.1)

- **Source statement**: In Section 4 (lines 313–317 of `arXiv:2608.28971v1`), for a proper face
  $F \in \mathrm{faces}(\mathcal{C})$ and a unit dual functional $\mathbf{a}$ with
  $\|\mathbf{a}\|^* = 1$ satisfying $F = \mathrm{argmin}_{\mathbf{x} \in \mathcal{C}}
  \langle \mathbf{a}, \mathbf{x} \rangle$, the exposing gap is written as
  $$\sigma(\mathbf{a}) := \min\{\langle \mathbf{a}, \mathbf{v} \rangle \mid \mathbf{v} \in
  \mathrm{vert}(\mathcal{C}) \setminus F\} = \min\{\langle \mathbf{a}, \mathbf{x} \rangle \mid
  \mathbf{x} \in \mathcal{C}[F]\} > 0,$$
  followed by $\mathrm{dist}(\mathrm{aff}(F), \mathcal{C}[F]) \ge \sigma(\mathbf{a})$ and
  Theorem 4.1. In the proof of Theorem 4.1 (line 344), the argument uses separation between
  $\mathrm{aff}(F_j)$ and $\mathcal{C}[F_j]$, which equals the translation-invariant difference
  $\min_{\mathbf{v} \in \mathrm{vert}(\mathcal{C}) \setminus F_j} \langle \mathbf{a}_j, \mathbf{v}
  \rangle - \min_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a}_j, \mathbf{x} \rangle$ rather
  than the unshifted minimum whenever $\min_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a},
  \mathbf{x} \rangle \neq 0$.
- **Counterexample**: Consider the shifted unit square $\mathcal{C} = [2, 3]^2 \subseteq
  \mathbb{R}^2$ endowed with the Euclidean norm. On the right facet $F_{\mathrm{right}} = \{x \in
  \mathcal{C} \mid x_0 = 3\}$, the unit vector $-\mathbf{e}_0$ exposes $F_{\mathrm{right}}$ (since
  $-x_0$ attains its minimum $-3$ on $\mathcal{C}$ along $x_0 = 3$), yet the unshifted minimum over
  $\mathrm{vert}(\mathcal{C}) \setminus F_{\mathrm{right}}$ is $-2 < 0$. On the left facet
  $F_{\mathrm{left}} = \{x \in \mathcal{C} \mid x_0 = 2\}$, the unit vector $\mathbf{e}_0$ exposes
  $F_{\mathrm{left}}$ and gives unshifted value $3$, strictly exceeding
  $\mathrm{dist}(\mathrm{aff}(F_{\mathrm{left}}), \mathcal{C}[F_{\mathrm{left}}]) = 1$ (and
  giving $3 > 1$ in the facet bound of Theorem 4.1 applied to $F_{\mathrm{left}}$).
- **Formal verification & repair**: Verified in [`Facets.lean`](Papers/arxiv_2608_28971/Facets.lean) via
  `unshiftedExposingGap_counterexample_shifted_square`. The amended definition `exposingGap`
  subtracts $\inf_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a}, \mathbf{x} \rangle$, coincides
  with the unshifted expression whenever $\inf_{\mathbf{x} \in \mathcal{C}} \langle \mathbf{a},
  \mathbf{x} \rangle = 0$ (`exposingGap_eq_unshiftedExposingGap_of_sInf_eq_zero`, as in all
  Section 6 examples), and satisfies `exposingGap_pos`, `exposingGap_le_setDist_affineSpan`,
  `exists_isFaceExposingDir_exposingGap_eq_setDist_affineSpan`, and Theorem 4.1
  (`one_div_norm_sum_exposingGap_le_setDist_affineSpan`,
  `sInf_one_div_norm_sum_exposingGap_le_facialDistFrom`) for arbitrary polytopes.

### 2. Vertex preservation in Lemma 5.1(c) (`Section 5`, lines 387–390)

- **Source statement**: In Section 5, Lemma 5.1(c) (, lines 387–390 of
  `arXiv:2608.28971v1`), for a polytope $\mathcal{C} \subseteq \mathbb{R}^n$, a matrix
  $A \in \mathbb{R}^{m \times n}$, $\mathcal{D} = A(\mathcal{C})$, and a proper face
  $G \in \mathrm{faces}(\mathcal{D})$ with $F := A^{-1}(G) \cap \mathcal{C}$, the statement asserts
  $$\mathrm{dist}(G, \mathcal{D}[G]) = \min\{\|A(\mathbf{y} - \mathbf{x})\| \mid \mathbf{x} \in
  F,\; \mathbf{y} \in \mathcal{C}[F]\}.$$
  The proof (lines 406–409) uses the equivalence $w \in \mathcal{D}[G] \iff w = A y$ for some
  $y \in \mathcal{C}[F]$; however, Lemma 5.1(a) gives only the one-way inclusion
  $\mathrm{vert}(\mathcal{D}) \subseteq A(\mathrm{vert}(\mathcal{C}))$, so a vertex of
  $\mathcal{C}$ outside $F$ may map to a non-extreme interior point of $\mathcal{D}$ outside
  $\mathcal{D}[G]$.
- **Counterexample**: Let $\mathcal{C} = \mathrm{conv}\{(0, 0),\, (1/2, 1),\, (1, 0)\} \subseteq
  \mathbb{R}^2$ and let $A : \mathbb{R}^2 \to \mathbb{R}^1$ be the first-coordinate projection
  $A(x_0, x_1) = x_0$, so $\mathcal{D} = [0, 1]$ with $\mathrm{vert}(\mathcal{D}) = \{0, 1\}$. For
  the proper face $G = \{0\} \subseteq \mathcal{D}$, we have $F = \{(0, 0)\}$,
  $\mathcal{D}[G] = \{1\}$, and $\mathcal{C}[F] = \mathrm{conv}\{(1/2, 1),\, (1, 0)\}$. Thus
  $\mathrm{dist}(G, \mathcal{D}[G]) = 1$, whereas $\min_{\mathbf{x} \in F,\, \mathbf{y} \in
  \mathcal{C}[F]} \|A(\mathbf{y} - \mathbf{x})\| = 1/2 < 1$.
- **Formal verification & repair**: Verified in [`LinearMaps.lean`](Papers/arxiv_2608_28971/LinearMaps.lean) via
  `lemma_transformed_part_c_counterexample`. The unconditional lower bound
  `sInf_norm_map_sub_le_setDist_image` ($\min_{\mathbf{x} \in F,\, \mathbf{y} \in
  \mathcal{C}[F]} \|A(\mathbf{y} - \mathbf{x})\| \le \mathrm{dist}(G, \mathcal{D}[G])$) holds for
  every continuous linear map, and exact equality `setDist_image_eq_sInf_norm_map_sub` holds
  whenever $A(\mathrm{vert}(\mathcal{C})) \subseteq \mathrm{vert}(\mathcal{D})$ (and more
  generally whenever $A(\mathrm{vert}(\mathcal{C}) \setminus F) \subseteq \mathcal{D}[G]$ in
  `setDist_image_eq_sInf_norm_map_sub_of_subset_vertexComp`), which holds both for nonsingular
  maps in Corollary 5.2 and for $A = [I \; -I]$ on the standard simplex in Example 6.2.

## Source & Attribution

- **Title**: *Calculus of the Facial Distance*
- **Author(s)**: Javier Pena, Elias Wirth
- **Copyright**: Copyright © 2026 Javier Pena, Elias Wirth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28971 (`arXiv:2608.28971v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, conjecture, remark, and example in
Sections 2–7 of `arXiv:2608.28971v1` (Section 1 is introductory motivation) is formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems. The paper's open Euclidean dimension-scaling conjecture (Conjecture 7.1) is
formalized as the `Prop` predicate `FacialDistUpperBoundConjecture` (and verified unconditionally
for all odd-dimensional simplices in Proposition 7.2, and under Euclidean Cartesian products in
Proposition 7.3), and Lacoste-Julien and Jaggi's vertex-insertion monotonicity conjecture
(Remark 7.5) is formally stated and refuted via Example 7.4.

## Module Map

| Source Section | Lean Module | Key Declarations |
| --- | --- | --- |
| Sec. 2 (Defs. 2.1–2.2), Sec. 3 (Lem. 3.3), Sec. 6 (Ex. 6.3 factor) | `Preliminaries.lean` | `nonemptyFaces`, `vertexComp`, `setDist`, `facialDistFrom`, `facialDist`, `facialDist_eq_sInf_setDist_affineSpan`, `facialDist_Icc` |
| Sec. 3 (Thm. 3.1, Prop. 3.2), Sec. 6 (Ex. 6.3), Sec. 7 (Prop. 7.3) | `Products.lean` | `IsDefiniteSeminorm`, `IsReasonableSeminorm`, `dualCoordSeminorm`, `ProdNormSpace`, `prodSet`, `diam_prodSet`, `facialDistFrom_prodSet`, `facialDist_prodSet`, `facialDist_symmUnitCube`, `facialDist_div_diam_piLp_two_le_of_affineDim` |
| Sec. 4 (Thm. 4.1, Cor. 4.2) | `Facets.lean` | `IsFaceExposingDir`, `IsFacetExposingDir`, `exposingGap`, `facetsFinset`, `activeFacets`, `incidentFacets`, `one_div_norm_sum_exposingGap_le_setDist_affineSpan`, `one_div_sum_facetsFinset_le_facialDist`, `unshiftedExposingGap_counterexample_shifted_square` |
| Sec. 5 (Lem. 5.1, Cor. 5.2) | `LinearMaps.lean` | `isPolytope_image`, `extremePoints_image_subset`, `preimage_inter_mem_nonemptyFaces`, `sInf_norm_map_sub_le_setDist_image`, `setDist_image_eq_sInf_norm_map_sub`, `nonemptyFacesEquiv`, `facialDistFrom_div_opNorm_symm_le_and_le_opNorm_mul`, `lemma_transformed_part_c_counterexample` |
| Sec. 6 (Ex. 6.1, Def. 6.5, Prop. 6.6, Ex. 6.7), Sec. 7 ratios | `SimplexLikeExamples.lean` | `IsSimplexLikePolytope`, `exists_coord_isInnerFaceExposingDir_of_isFacet`, `one_div_sqrt_le_facialDist_of_isSimplexLikePolytope`, `euclideanStdSimplex`, `one_div_sqrt_sub_one_le_facialDist_euclideanStdSimplex`, `facialDist_euclideanStdSimplex`, `diam_euclideanStdSimplex`, `sqrt_two_div_sqrt_le_facialDist_div_diam_euclideanStdSimplex` |
| Sec. 6 (Ex. 6.4), Sec. 7 ratio | `BirkhoffExamples.lean` | `isPolytope_doublyStochastic`, `birkhoffFacet`, `isFacet_birkhoffFacet`, `exists_eq_birkhoffFacet_of_isFacet`, `entryDual`, `one_div_sqrt_sq_sub_one_le_facialDist_doublyStochastic`, `diam_doublyStochastic`, `one_div_mul_sqrt_two_mul_le_facialDist_div_diam_doublyStochastic` |
| Sec. 6 (Ex. 6.2), Sec. 7 ratio | `L1UnitBall.lean` | `signedDiffMap`, `euclideanUnitCrosspolytope_eq_image_signedDiffMap`, `extremePoints_euclideanUnitCrosspolytope`, `setDist_face_euclideanUnitCrosspolytope`, `facialDist_euclideanUnitCrosspolytope`, `diam_euclideanUnitCrosspolytope`, `one_div_two_mul_sqrt_le_facialDist_div_diam_crosspolytope` |
| Sec. 7 (Conj. 7.1, Prop. 7.2, Ex. 7.4, Rem. 7.5) | `ConjectureAndCounterexamples.lean` | `FacialDistUpperBoundWith`, `FacialDistUpperBoundConjecture`, `facialDist_div_diam_closedSimplex_le_of_odd`, `facialDist_div_diam_le_of_isSimplex_of_odd`, `distortedL1Ball`, `reducedDistortedL1Ball`, `LacosteJulienJaggiVertexMonotonicity`, `not_lacosteJulienJaggiVertexMonotonicity`, `facialDist_and_ratio_lt_distortedL1Ball` |
| Umbrella export | `Papers/arxiv_2608_28971.lean` | Re-exports all eight modules |
