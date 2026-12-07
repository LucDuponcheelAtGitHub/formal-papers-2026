# Single Lie Brackets on Closed Manifolds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zeyu Zeng, *Single Lie Brackets on Closed Manifolds* (`arXiv:2609.05958`).

## Source & Attribution

- **Title**: *Single Lie Brackets on Closed Manifolds*
- **Author(s)**: Zeyu Zeng
- **Copyright**: Copyright © 2026 Zeyu Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05958 (`arXiv:2609.05958v2`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of Sections 1–7 of `arXiv:2609.05958` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and isolated inside `namespace Papers.arxiv_2609_05958`.

- **Main Theorem (`Theorem 1.1`)**: For every closed smooth manifold `M` (compact and boundaryless, without assuming orientability or connectedness) and every smooth vector field `X` on `M`, there exist smooth vector fields `Y, Z` on `M` such that `[Y, Z] = X` (`Papers.arxiv_2609_05958.exists_mlieBracket_eq`).
- **Cotangent-Bundle Consequence (`Corollary 7.1`)**: On a closed smooth manifold `M`, every smooth fiberwise linear function `F : T*M → ℝ` can be written as `F = {G, H}` for smooth fiberwise linear functions `G, H : T*M → ℝ` with respect to the canonical cotangent symplectic structure (`Papers.arxiv_2609_05958.Cotangent.exists_poissonBracket_eq`).

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_05958.*`) |
|:--- |:--- |:--- |
| **§1** Introduction & 1D circle case | `Papers/arxiv_2609_05958/CircleBracket.lean`, `Papers/arxiv_2609_05958/CircleManifold.lean` | `AddCircle.exists_mlieBracket_eq`, `Manifold.exists_diffeomorph_addCircle_of_finrank_eq_one`, `Manifold.nonempty_diffeomorph_addCircle_of_finrank_eq_one`, `Manifold.exists_mlieBracket_eq_of_finrank_eq_one` |
| **§2.1** Flow pushforward & Eq. (2.1) | `Papers/arxiv_2609_05958/FlowPushforward.lean` | `VectorField.flowPushforward`, `VectorField.hasDerivAt_flowPushforward`, `VectorField.hasDerivAt_flowPushforward_eq_mlieBracket`, `VectorField.flowTransportIntegral`, `VectorField.mlieBracket_flowTransportIntegral` |
| **§2** Lemma 2.1 & Lemma 2.2 | `Papers/arxiv_2609_05958/FiniteTransport.lean` | `VectorField.exists_mlieBracket_eq_near`, `VectorField.exists_mlieBracket_eq_near_of_tsupport_ge`, `VectorField.exists_mlieBracket_eq_near_of_tsupport_le`, `VectorField.exists_mlieBracket_eq_near_relative` |
| **§3.1** Smooth parameter rectangle loop (Eq. (3.1)) | `Papers/arxiv_2609_05958/RectLoop.lean` | `VectorField.smoothRamp`, `VectorField.rectLoopA`, `VectorField.rectLoopC`, `VectorField.rectLoop` |
| **§3.1** Lemma 3.1 (transverse shift) | `Papers/arxiv_2609_05958/SmoothLoop.lean` | `VectorField.transverseShiftDiffeomorph`, `VectorField.transverseShift_loop_integral`, `VectorField.exists_transverseShift` |
| **§3.2** Lemma 3.2 (scalar connector) | `Papers/arxiv_2609_05958/ScalarConnector.lean` | `VectorField.scalarRefPair`, `VectorField.mlieBracket_scalarRefPair`, `VectorField.exists_scalarConnector_box`, `VectorField.exists_scalarConnector` |
| **§4.1** Normal-component bracket formula (Eq. (4.1)) | `Papers/arxiv_2609_05958/NormalComponent.lean` | `VectorField.mlieBracket_prod_fst`, `VectorField.mlieBracket_prod_mk_fst` |
| **§4.1** Lemma 4.1 (positive normal component) | `Papers/arxiv_2609_05958/NormalComponent.lean` | `VectorField.exists_positive_normal_component` |
| **§4.2** Flow straightening & exit defect (Eq. (4.3)) | `Papers/arxiv_2609_05958/FlowStraightening.lean` | `VectorField.graphExitDefect`, `VectorField.exists_flowStraighteningDiffeomorph` |
| **§4.2** Proposition 4.2 (graph connector) | `Papers/arxiv_2609_05958/GraphConnector.lean` | `VectorField.exists_graphConnector` |
| **§5** Lemma 5.1 & Proposition 5.2 | `Papers/arxiv_2609_05958/EquatorialBelt.lean` | `Manifold.exists_isMorse_near_equator`, `VectorField.exists_exterior_solution` |
| **§6 & §1** Flow-box chart, two-cap completion, & Theorem 1.1 | `Papers/arxiv_2609_05958/FlowBoxChart.lean`, `Papers/arxiv_2609_05958/MainTheorem.lean` | `exists_flowBox_chart`, `exists_mlieBracket_eq_of_connectedSpace`, `exists_mlieBracket_eq` |
| **§7** Fiberwise linear evaluation & Poisson bracket | `Papers/arxiv_2609_05958/CotangentFiberwise.lean` | `Cotangent.cotangentEval`, `Cotangent.IsFiberwiseLinear`, `Cotangent.existsUnique_cotangentEval_eq_of_compactSpace`, `Cotangent.poissonBracket_cotangentEval_of_compactSpace` |
| **§7** Corollary 7.1 & closed-manifold specializations | `Papers/arxiv_2609_05958/CotangentPoisson.lean` | `Cotangent.exists_poissonBracket_eq`, `Cotangent.exists_mlieBracket_eq_addCircle`, `Cotangent.exists_poissonBracket_eq_addCircle`, `Cotangent.exists_mlieBracket_eq_torus2`, `Cotangent.exists_poissonBracket_eq_torus2`, `Cotangent.exists_mlieBracket_eq_disjointUnion_addCircle` |
| Umbrella module | `Papers/arxiv_2609_05958.lean` | Re-exports all modules above |
