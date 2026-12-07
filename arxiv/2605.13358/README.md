# Petrov Type Extension for Multivalued Contraction Mappings (`arXiv:2605.13358`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hakan Sahin, Mustafa Aslantas, and Ishak Altun, *Petrov type extension for multivalued contraction mappings* (`arXiv:2605.13358`). All formalizations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Petrov type extension for multivalued contraction mappings*
- **Author(s)**: Hakan Sahin, Mustafa Aslantas, Ishak ALtun
- **Copyright**: Copyright © 2026 Hakan Sahin, Mustafa Aslantas, Ishak ALtun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13358 (`arXiv:2605.13358v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and concrete separating example in `Manuscript.tex` (`arXiv:2605.13358`) is formalized faithfully under `namespace Papers.arxiv_2605_13358`, using the canonical `Metric.ClosedBoundeds`, `Metric.IsClosedBoundedValued`, `Function.IsMultivaluedFixedPt`, `Metric.IsMultivaluedContractionWith`, `trianglePerimeter`, and `IsTrianglePerimeterContraction` abstractions.

- **Section 1 (Preliminaries)**: Nadler's fixed-point theorem (`nadler_fixed_point`), Petrov's fixed-point theorem (`petrov_fixed_point`), generalized Kannan type mappings (`IsGenKannanContractionWith`, `IsGenKannanContraction`), the Kannan `a < 1/3` bridge (`IsGenKannanContractionWith.of_isKannanContraction`), the Petrov--Bisht fixed-point theorem with `|Fix(T)| ≤ 2` (`petrov_bisht_fixed_point`), and multivalued iterates and prime periodicity (`multivaluedIterate`, `IsMultivaluedPeriodicPt`, `HasMultivaluedPrimePeriod`).
- **Section 2 (Main Results)**: Multivalued `λ`-contracting perimeters of triangles mappings (`IsMultivaluedTrianglePerimeterContractionWith`, `IsMultivaluedTrianglePerimeterContraction`), equivalence with multivalued `λ`-contractions when distinctness is dropped (`forall_hausdorff_trianglePerimeter_iff_isMultivaluedContractionWith`), Hausdorff continuity into `Metric.ClosedBoundeds` (`continuous_cb`), accumulation-point Nadler contraction (`hausdorffDist_le_mul_of_accPt`) and perfect-space collapse (`of_perfectSpace`), the property of forming a triangle (`HasFormingTriangleProp`), its prime-period-2 criterion (`hasFormingTriangleProp_of_not_hasMultivaluedPrimePeriod_two`), the main fixed-point theorem for `λ ∈ [0, 1/2)` (`exists_isMultivaluedFixedPt_of_lt_half`), and its prime-period-2 corollary (`exists_isMultivaluedFixedPt_of_not_hasMultivaluedPrimePeriod_two`).
- **Section 2 Examples & Section 3 Sharpness**:
  - **Example 1 & Section 3 sharpness (`λ ≥ 3/4`)**: 6-point parity metric space `Ex1Point` and cyclic map `ex1Map`, which is not a multivalued contraction (`not_isMultivaluedContraction_ex1Map`), satisfies the triangle-perimeter condition for every `λ ∈ [3/4, 1)` (`isMultivaluedTrianglePerimeterContractionWith_ex1Map`), and has no fixed points (`not_isMultivaluedFixedPt_ex1Map`).
  - **Example 2**: 7-point parity metric space `Ex2Point` and 4-element shift `ex2Map`, showing that `HasFormingTriangleProp` (`hasFormingTriangleProp_ex2Map`) strictly weakens the absence of prime-period-2 points (`hasMultivaluedPrimePeriod_ex2Map_zero`).
  - **Example 3**: Complete 5-point subspace `ex3Space = {0, 1, 4, 5, 6} ⊆ ℝ` with `ex3Map`, which fails `IsMultivaluedContraction` (`not_isMultivaluedContraction_ex3Map`), satisfies `IsMultivaluedTrianglePerimeterContractionWith (3 / 8) ex3Map`, has no prime-period-2 points (`not_hasMultivaluedPrimePeriod_two_ex3Map`), satisfies `HasFormingTriangleProp` (`hasFormingTriangleProp_ex3Map`), and explicitly inhabits the hypotheses of `exists_isMultivaluedFixedPt_of_lt_half` (`ex3Map_joint_nonvacuity`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2605_13358/Preliminaries.lean) | Section 1 background theorems, generalized Kannan contractions, multivalued iterates & periodicity |
| [MainTheorem.lean](Papers/arxiv_2605_13358/MainTheorem.lean) | Multivalued triangle-perimeter contractions, continuity, forming-triangle property, main theorem & corollary |
| [Examples.lean](Papers/arxiv_2605_13358/Examples.lean) | Examples 1--3, Section 3 `λ ≥ 3/4` sharpness witness, and Example 3 non-vacuity check |
| [../arxiv-2605.13358.lean](Papers/arxiv_2605_13358/) | Public umbrella module re-exporting `Preliminaries`, `MainTheorem`, and `Examples` |
