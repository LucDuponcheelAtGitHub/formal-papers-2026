# Mixed Minkowski–Covering Inequalities for Convex Bodies and Lattices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.06291v1` (*Mixed Minkowski-Covering Inequalities for Convex Bodies and Lattices* by Aled Williams).

## Source & Attribution

- **Title**: *Mixed Minkowski-Covering Inequalities for Convex Bodies and Lattices*
- **Author(s)**: Aled Williams
- **Copyright**: Copyright © 2026 Aled Williams (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06291 (`arXiv:2606.06291`, `arXiv:2606.06291v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, main theorems, sharpness families, and asymptotic/comparison statements in `arXiv:2606.06291v1` (Sections 1–4, including Examples 1–3, Theorem 1, Corollaries 2–3, the intermediate sharpness family $J_{n, r, T}$ and Figure 1 instance $J_{3, 1, 3}$, the covering radius $\mu(J_{n, r, T}, \mathbb{Z}^n) = \frac{1}{2}(1 + r/T)$, and the Jarník–Minkowski comparison) are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section | Key Declarations (`namespace Papers.arxiv_2606_06291`) |
|:--- |:--- |:--- |
| `Papers/arxiv-2606.06291/Preliminaries.lean` | Section 1 & Section 3 | `covolume_le_coveringRadius_pow_mul_volumeReal`, `prod_successiveMin_ge_minkowski_lower`, `sectionLattice`, `projectedLattice`, `sectionBody`, `projectedBody`, `successiveMin_sectionBody_le`, `covolume_eq_covolume_sectionLattice_mul_covolume_projectedLattice` |
| `Papers/arxiv-2606.06291/RogersShephardSection.lean` | Section 3 (Rogers–Shephard 1958) | `setIntegral_one_sub_gauge_pow_general`, `rogers_shephard_section_projection` |
| `Papers/arxiv-2606.06291/MainTheorem.lean` | Section 2 & Section 3 | `exists_linearIndependent_mem_smul_successiveMin`, `quotientCoveringRadius`, `quotientCoveringRadius_le_coveringRadius`, `mixed_minkowski_covering_quotient` (Theorem 1), `mixed_minkowski_covering_radius` (Corollary 2), `coveringMin`, `mixed_minkowski_covering_minima` (Corollary 3), `mixed_minkowski_covering_radius_zero_iff`, `mixed_minkowski_covering_quotient_finrank_iff` |
| `Papers/arxiv-2606.06291/Sharpness.lean` | Section 1 & Section 4 | `example_unitCube_successiveMin`, `example_unitCube_coveringRadius`, `example_unitBall_coveringRadius`, `sharpness_endpoint_zero`, `sharpness_endpoint_finrank`, `sharpBody`, `sharpBody_successiveMin_eq_inv`, `sharpBody_quotientCoveringRadius`, `volume_real_sharpBody`, `sharpness_intermediate_family`, `sharpness_J_3_1_3`, `coveringRadius_sharpBody`, `sharpBody_coveringRadius_ratio`, `tendsto_sharpBody_coveringRadius_ratio`, `jarnik_minkowski_bound`, `corollary_improves_jarnik_minkowski` |
| `Papers/arxiv-2606.06291.lean` | Umbrella export | Publicly re-exports all four modules |
