# A Rigidity Theorem for Flat Graph Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions (`arXiv:2609.27646`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu,
and Gabriel-Eduard Vîlcu, *A Rigidity Theorem for Flat Graph Hypersurfaces of
Variable-Returns-to-Scale Cobb--Douglas Production Functions*
(`A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`,
`arXiv:2609.27646`, 2026-09-23). All formalization declarations reside in
`namespace Papers.arxiv_2609_27646`.

## Formalization Notes

Source file: `A_Rigidity_Theorem_for_Flat_Graph_Hypersurfaces.tex`
(Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu, and Gabriel-Eduard Vîlcu,
*A Rigidity Theorem for Flat Graph Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions*, `arXiv:2609.27646`, 2026-09-23).

None.

## Source & Attribution

- **Title**: *A Rigidity Theorem for Flat Graph Hypersurfaces of Variable-Returns-to-Scale Cobb--Douglas Production Functions*
- **Author(s)**: Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu
- **Copyright**: Copyright © 2026 Bang-Yen Chen, Sharief Deshmukh, Nasser Bin Turki, Alina-Daniela Vîlcu, Gabriel-Eduard Vîlcu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.27646 (`arXiv:2609.27646v1`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes Sections 2 through 6 of `arXiv:2609.27646` (all compiled definitions,
  lemmas, propositions, theorems, corollaries, and higher-dimensional sharpness examples), including
  the intrinsic Riemannian metric and Levi-Civita curvature characterization of graph flatness on
  `EuclideanSpace ℝ (Fin n)`.

## Module Structure

| Section in source | Module | Key contents |
|:--- |:--- |:--- |
| Section 2 | [`VariableReturnsModel.lean`](Papers/arxiv_2609_27646/VariableReturnsModel.lean) | Positive orthant `posOrthant`, relative homogeneity `IsHomogeneousOn`, variable-exponent Cobb--Douglas models `IsVrsCobbDouglas`, elasticity identity, and homogeneous characterization |
| Section 2 (witnesses) | [`VrsWitnesses.lean`](Papers/arxiv_2609_27646/VrsWitnesses.lean) | Three-input open convex cone `witnessDomain3` and non-constant degree-zero variable exponents `witnessExpSq3`, `witnessExpDegOne3` |
| Section 3 (coordinates) | [`LogCoordinates.lean`](Papers/arxiv_2609_27646/LogCoordinates.lean) | Logarithmic ratio and scale coordinates (`logRatioCoord`, `logScaleCoord`), inverse `expFromLogCoords`, open partial homeomorphism `logCoordPartialHomeomorph`, and domains `logCoordDomain`, `logRatioDomain` |
| Section 3 (representation) | [`LogRepresentation.lean`](Papers/arxiv_2609_27646/LogRepresentation.lean) | Exponent-field reduction `logExponentField`, logarithmic return-to-scale index `logReturnToScale`, structural representation `logBaseFun`, and `n = 3` evaluations |
| Section 4 (Hessian flatness) | [`GraphFlatness.lean`](Papers/arxiv_2609_27646/GraphFlatness.lean) | Gauss-equation curvature `graphRiemannCurvature`, Hessian rank `≤ 1` characterization, `2 × 2` determinant criterion, affine restriction stability, and quadratic witnesses |
| Section 4 (intrinsic metric) | [`GraphInducedMetric.lean`](Papers/arxiv_2609_27646/GraphInducedMetric.lean) | Induced Riemannian metric `graphInducedMetric` and Levi-Civita `(0, 4)`/`(1, 3)` curvature tensor bridge |
| Section 5.1 | [`TwoDimLogRigidity.lean`](Papers/arxiv_2609_27646/TwoDimLogRigidity.lean) | Log-ratio image topology, second Fréchet derivative chain rule, explicit `2 × 2` logarithmic Hessian determinant polynomial, and two-dimensional rigidity |
| Sections 5.2–5.3 | [`AffineLogSections.lean`](Papers/arxiv_2609_27646/AffineLogSections.lean) | Coordinate-line restrictions `coordLine`, component intervals `coordLineComponent`, and affine logarithmic sections `affineLogSection` |
| Section 6 (Euler & effective 2D) | [`HomogeneousEuler.lean`](Papers/arxiv_2609_27646/HomogeneousEuler.lean) | Hessian-gradient rank bridge, Euler radial identities, and effective two-input sufficiency `isFlatGraphOn_comp_linear_fin_two` |
| Section 6 (power-linear class) | [`HomogeneousPowerClass.lean`](Papers/arxiv_2609_27646/HomogeneousPowerClass.lean) | Degree-zero nonconstancy exclusion, power-of-linear-form converse, and non-degree-one (`β ≠ 0, 1`) homogeneous classification |
| Section 6 (degree-one classification) | [`HomogeneousClassification.lean`](Papers/arxiv_2609_27646/HomogeneousClassification.lean) | Open rank-one locus `rankOneSet`, local regular-curve envelope `rankOneSet_envelope_rep`, linearity on zero-Hessian regions, and unified homogeneous classification `homogeneous_flat_classification` |
| Section 6 (sharpness) | [`HomogeneousSharpness.lean`](Papers/arxiv_2609_27646/HomogeneousSharpness.lean) | Two-input degree-one automatic flatness, effective two-input example `√(x₀² + x₁²)`, `n > 2` norm counterexample `not_isFlatGraphOn_euclidNorm`, and rank-one locus inhabitation |
| Sections 5.4 & Corollary 6.2 | [`MultidimRigidity.lean`](Papers/arxiv_2609_27646/MultidimRigidity.lean) | Main rigidity theorem `const_localReturnToScaleIndex_of_isFlatGraphOn`, homogeneity corollary, VRS classification `vrs_flat_classification`, and joint `n = 3` witnesses |
| Umbrella | [`../arxiv-2609.27646.lean`](Papers/arxiv_2609_27646/) | Public re-export of all thirteen submodules |
| Formalization Notes | `## Formalization Notes` | `None.` |
