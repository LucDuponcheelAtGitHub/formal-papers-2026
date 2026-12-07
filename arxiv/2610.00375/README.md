# Optimal Discrepancy for Triangles (`arXiv:2610.00375v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov, *Optimal discrepancy for triangles* (`arXiv:2610.00375`,
`arXiv:2610.00375v2`), establishing that every $n$-point configuration in the Euclidean plane
$\mathbb{R}^2$ admits a $\{-1, +1\}$-coloring whose combinatorial discrepancy across all planar
triangles is $O(n^{1/4})$.

## Formalization Notes

- **Author**: Gleb Smirnov
- **Source**: `arXiv:2610.00375` (`arXiv:2610.00375v2`, https://arxiv.org/abs/2610.00375)

None.

## Source & Attribution

- **Title**: *Optimal discrepancy for triangles*
- **Author(s)**: Gleb Smirnov
- **Copyright**: Copyright © 2026 Gleb Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.00375 (`arXiv:2610.00375`, `arXiv:2610.00375v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, construction, lemma, proposition, and theorem in
`main.tex` (`arXiv:2610.00375v2`) is formalized inside
`namespace Papers.arxiv_2610_00375` and proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). No external megatheorems and no unproved conjecture or preprint
hypotheses are assumed; both the cited shallow-packing theorem for planar halfplane traces and the
online smooth-density vector-thinning theorem are proved directly under standard Lean axioms.

## Module Map

- `Papers/arxiv_2610_00375.lean`: top-level umbrella module exporting all paper modules.
- `Papers/arxiv_2610_00375/Defs.lean`: planar affine halfplanes (`IsHalfplane`), planar triangles
  (`IsTriangle`, `isTriangle_closedInterior`), point sets and prefixes (`pointSet`,
  `prefixPointSet`), halfplane traces (`halfplaneTraces`, `indexHalfplaneTraces`), indicator
  vectors and discrepancy pairings (`indicatorVec`, `coloringSum`, `prefixColoringSum`,
  `setColoringSum`), symmetric slab intersections (`slabBody`), halfplane discrepancy bodies
  (`halfplaneBody`, `halfplaneBody_subset_box`), and Dirichlet gradient energy (`gradEnergy`).
- `Papers/arxiv_2610_00375/Slabs.lean`: Section 2 — quadratic partitions of unity
  (`IsQuadraticPartitionOfUnity`) and product gradient-energy additivity, translation-invariant 1D
  smooth partitions, IMS localization on bounded slab intersections (`slab_ims_localization`), and
  the Gaussian Fisher-energy bound (`exists_smooth_compactSupport_slabBody_le`, `prop_slabs`).
- `Papers/arxiv_2610_00375/Packing.lean`: Section 3 (Part 1) — planar Radon obstruction yielding
  VC-dimension $\le 3$ for halfplane traces, quadratic primal-shatter trace growth, and the
  $O((n/\delta)^2)$ packing bound for $\delta$-separated halfplane trace families (`thm_packing`,
  `thm_packing_finset`, `thm_packing_index`), built on the general primal-shatter packing module
  `PaperLib/Combinatorics/SetFamily/ShallowPacking.lean`.
- `Papers/arxiv_2610_00375/Chaining.lean`: Section 3 (Part 2) — dyadic net hierarchy, parent chains,
  telescoping indicator increments, peaked slab-width schedule $b_i = n^{1/4} 2^{-|i - i_*|/4}$,
  two-regime Fisher cost summation, and rescaled smooth test densities supported in $K_D(X)$ with
  gradient energy $O(n^{3/2}/D^2)$ (`exists_smooth_compactSupport_halfplaneBody_le`,
  `prop_halfplanes`).
- `Papers/arxiv_2610_00375/OnlineThinning.lean`: Section 4 (Part 1) — causal online acceptance
  rules (`IsOnlineAcceptRule`), directional $L^1$-shift bound via $L^2$ directional derivatives,
  and backward dynamic-programming online vector thinning (`thm_SV_rademacher`, `thm_SV`).
- `Papers/arxiv_2610_00375/PrefixHalfplanes.lean`: Section 4 (Part 2) & Section 1 — partial
  coloring with at most $n/2$ zeros and $O(n^{1/4})$ prefix halfplane discrepancy (`lem_partial`,
  `lem_partial_of_injective`) and Spencer iteration to full $\{-1, 1\}^n$ prefix-halfplane
  colorings (`thm_prefix`, `thm_prefix1`, `thm_prefix1_of_injective`).
- `Papers/arxiv_2610_00375/VerticalTriangles.lean`: Section 5 (Part 1) — first-coordinate ordering
  (`IsFirstCoordOrdered`), corner wedges (`cornerRegion`, `abs_setColoringSum_cornerRegion_le`),
  interfix strips (`interfixRegion`, `abs_setColoringSum_interfixRegion_le`), and discrepancy of
  triangles with a vertical side (`HasVerticalSide`, `abs_setColoringSum_of_hasVerticalSide`).
- `Papers/arxiv_2610_00375/Triangles.lean`: Section 5 (Part 2) & Section 1 — decomposition of
  arbitrary planar triangles into vertical-side pieces (`exists_hasVerticalSide_union`), optimal
  $O(n^{1/4})$ triangle discrepancy (`exists_coloring_triangles`, `thm_triangles`,
  `thm_triangles_sec5`, `thm_triangles_finset`), halfplane-to-triangle trace reduction
  (`exists_isTriangle_inter_eq_of_isHalfplane`), and intended-domain non-vacuity checks.

## Summary of Main Results

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2610_00375` |
|:--- |:--- |
| Theorem 1.1 | `thm_triangles`, `exists_coloring_triangles`, `thm_triangles_finset`, `thm_triangles_affineTriangle` |
| Halfplane-to-triangle sharpness reduction (§1) | `exists_isTriangle_inter_eq_of_isHalfplane` |
| Theorem 1.2 | `thm_prefix1`, `thm_prefix1_of_injective`, `exists_coloring_prefix_halfplanes` |
| Proposition 2.1 | `prop_slabs`, `exists_smooth_compactSupport_slabBody_le` |
| Lemma 2.2 | `IsQuadraticPartitionOfUnity.prod`, `IsQuadraticPartitionOfUnity.tsum_norm_gradient_prod_sq`, `IsQuadraticPartitionOfUnity.finProd`, `IsQuadraticPartitionOfUnity.tsum_norm_gradient_finProd_sq` |
| Lemma 2.3 | `slab_ims_localization`, `slab_ims_localization_integral` |
| Theorem 3.1 | `thm_packing`, `thm_packing_finset`, `thm_packing_index`, `card_le_halfplanePackingConst` |
| Proposition 3.2 | `prop_halfplanes`, `exists_smooth_compactSupport_halfplaneBody_le` |
| Theorem 4.1 | `thm_prefix`, `exists_coloring_prefix_halfplanes` |
| Theorem 4.2 | `thm_SV`, `thm_SV_rademacher` |
| Lemma 4.3 | `lem_partial`, `lem_partial_of_injective`, `exists_partial_coloring_prefix_halfplanes` |
| Section 5 Theorem | `thm_triangles_sec5`, `abs_setColoringSum_cornerRegion_le`, `abs_setColoringSum_interfixRegion_le`, `abs_setColoringSum_of_hasVerticalSide`, `exists_hasVerticalSide_union` |
