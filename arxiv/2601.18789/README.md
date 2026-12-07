# Uniformly Balanced $H$-Factors in Multicoloured Complete Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.18789v1`.

## Source & Attribution

- **Title**: *Uniformly balanced $H$-factors in multicoloured complete graphs*
- **Author(s)**: Agnijo Banerjee, Lawrence Hollom
- **Copyright**: Copyright © 2026 Agnijo Banerjee, Lawrence Hollom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18789 (`arXiv:2601.18789v1`); arXiv `math.CO` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2601.18789v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every theorem, lemma, observation, definition, and proof argument in `arXiv:2601.18789v1` is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved assumptions:

- **Balanced $k$-colouring $H$-factor theorem** (, Section 1 & Section 2): `Papers.arxiv_2601_18789.exists_balanced_hFactor_of_isBalanced` (with explicit constant $C = (8kr)^{(8kr)^k}$) and `Papers.arxiv_2601_18789.exists_const_balanced_hFactor_of_isBalanced`, together with the affirmative resolution `Papers.arxiv_2601_18789.hasUniformBalancedFactorBound` of Hollom's uniform $H$-factor deviation problem.
- **Unit-sphere palette $H$-factor theorem** (, Section 1 & Section 5): `Papers.arxiv_2601_18789.exists_balanced_hFactor` (for arbitrary $S \subseteq \mathbb{S}^{d-1}$ of size $k$) and `Papers.arxiv_2601_18789.exists_balanced_hFactor_simplex` (with explicit constant $C = (8dr)^{(8dr)^{d+1}}$ when $S$ is the vertex set of a regular $(d+1)$-simplex on $\mathbb{S}^{d-1}$).
- **Balanced $K_r$-factor theorem & local vertex-swap geometry** (, Section 3 & Section 4): `Papers.arxiv_2601_18789.exists_balanced_clique_factor` and `Papers.arxiv_2601_18789.exists_balanced_clique_factor_simplex` ($C = (8dr)^{(8dr)^{d+1}-1}$), built from the contradictory swap criterion (`isContradictorySwap_of_weight_diff_gt`), angle-cone codimension and projection bounds (`exists_angle_small_swaps`, `exists_angle_codim`, `exists_angle_relation`, `exists_angle_jump`), perturbed hyperplane partition ordering (`isIncreasingSwap_iff_inner_perturbedNormal_pos`), double-counting swap-edge incidence identities (`edge_incidence_double_count_ineq`), and explicit $A_d$ lattice / Gram–Schmidt bounds (`simplex_angle_small_swaps_bound`, `simplex_angle_codim_bound`, `simplex_angle_relation_bound`).
- **Historical & concluding open problems**: the Pardey–Rautenbach conjecture (, *Discrete Math.* 345 (2022), 112701) is stated as `SimpleGraph.BalancedPerfectMatchingConjecture` in `PaperLib.Combinatorics.EdgeColoring.BalancedFactor` (not assumed by any theorem), and the concluding questions are stated as `BoundedDegreeBalancedCopyQuestion` and `ContinuousSphereFactorBoundQuestion` in `Papers.arxiv_2601_18789.MainTheorems`.

## Module Map

- `Papers/arxiv_2601_18789.lean`: Root export module for `Papers.arxiv_2601_18789`.
- `Papers/arxiv_2601_18789/SwapSpace.lean`: Edge-colour count set $Y$, swap difference set $X$, swap vectors $g(x)$, swap angles $\theta(x)$, and angle cones $W_\theta$.
- `Papers/arxiv_2601_18789/SubspaceProjection.lean`: Spanning under $0 \in \mathrm{conv}(S)$ and affine-orthogonal projection onto $\mathrm{vectorSpan}(S)$ with Pythagorean discrepancy transfer.
- `Papers/arxiv_2601_18789/SimplexGeometry.lean`: Regular unit simplices in $\mathbb{R}^d$, canonical simplex construction, and $A_d$ lattice norm, Gram determinant, and Hadamard bounds.
- `Papers/arxiv_2601_18789/SimplexBounds.lean`: Quantitative exponent and Cauchy–Schwarz bounds for regular simplices.
- `Papers/arxiv_2601_18789/SwapWeights.lean`: Edge and factor weights, vertex-swap subgraphs $F_{u \leftrightarrow v}$, and the contradictory swap criterion.
- `Papers/arxiv_2601_18789/DoubleCounting.lean`: Double-counting swap-edge incidence sums and averaging inequalities.
- `Papers/arxiv_2601_18789/HyperplanePartition.lean`: Angle-cone bounds, pigeonhole angle jump, perturbed hyperplane $W$ and normal $w'$, and translate partition total order.
- `Papers/arxiv_2601_18789/SimplexCliqueFactor.lean`: Explicit regular-simplex angle bounds and the balanced $K_r$-factor theorems.
- `Papers/arxiv_2601_18789/HFactorReduction.lean`: Symmetric-group $S_r$ block averaging from $K_r$-factors to $H$-factors and regular-simplex $L^1$ discrepancy deduction.
- `Papers/arxiv_2601_18789/MainTheorems.lean`: Main theorems, resolution of Hollom's question, concluding open questions, and intended-domain non-vacuity checks.
- `PaperLib/Combinatorics/SimpleGraph/HFactor.lean`: Reusable graph $H$-factor theory, $1$-factor equivalence, divisibility characterization on $K_n$, and `SimpleGraph.subfactorGraph`.
- `PaperLib/Combinatorics/EdgeColoring/BalancedFactor.lean`: Balanced edge labelings, $L^1$ factor deviation, and the Pardey–Rautenbach conjecture.

## Formalization Notes

**Paper**: Agnijo Banerjee and Lawrence Hollom, *Uniformly balanced $H$-factors in multicoloured complete graphs*, `arXiv:2601.18789v1` (https://arxiv.org/abs/2601.18789).

None. Every numbered theorem, lemma, and observation of `arXiv:2601.18789v1` holds as stated under standard Lean axioms.
