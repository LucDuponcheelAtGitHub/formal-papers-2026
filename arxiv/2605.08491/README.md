# Local Nonconvexity Indices for $C^{1,1}$ Functions via Generalized Hessians

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
Marina Palaisti's preprint *Local Nonconvexity Indices for $C^{1,1}$ Functions via Generalized
Hessians* (`arXiv:2605.08491`).

## Formalization Notes

No substantive mathematical divergences from the source preprint. All 11 numbered lemmas, propositions, and theorems, as well as all definitions and Section 7 examples, are formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Local Nonconvexity Indices for \(C^{1,1}\) Functions via Generalized Hessians*
- **Author(s)**: Marina Palaisti
- **Copyright**: Copyright © 2026 Marina Palaisti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.08491 (`arXiv:2605.08491v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, and explicit examples in `arXiv:2605.08491`
(`local_non-convexity_indices.tex`) are formalized unconditionally
under standard Lean axioms under `namespace Papers.arxiv_2605_08491`:

| Preprint Section & Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2: Smooth local index & PSD cone distance (Lemma 2.1) | [SpectralIndex.lean](Papers/arxiv_2605_08491/SpectralIndex.lean) | `posPart`, `negPart`, `spectralNonconvexity`, `inf_traceNorm_sub_posSemidef_eq`, `smoothLoc`, `smoothNloc`, `smoothConv` |
| Section 3: Generalized Hessian sets (Definition 3.1, Proposition 3.2) | [GeneralizedHessian.lean](Papers/arxiv_2605_08491/GeneralizedHessian.lean) | `IsC11On`, `limitingHessian`, `generalizedHessian`, `nonempty_generalizedHessian`, `isCompact_generalizedHessian`, `convex_generalizedHessian`, `generalizedHessian_eq_singleton_of_contDiffAt`, `generalizedHessian_comp_orthMap` |
| Section 4: Interval-valued & normalized indices (Definition 4.1, Proposition 4.2, Definition 4.4) | [GeneralizedHessian.lean](Papers/arxiv_2605_08491/GeneralizedHessian.lean) | `lowerLoc`, `upperLoc`, `locInterval`, `locInterval_eq_Icc`, `lowerNloc`, `upperNloc`, `lowerConv`, `upperConv` |
| Section 5: Structural properties (Propositions 5.1, 5.2, 5.4, 5.5, Theorem 5.7) | [StructuralProperties.lean](Papers/arxiv_2605_08491/StructuralProperties.lean) | `lowerLoc_eq_smoothLoc_of_contDiffAt`, `posSemidef_of_mem_generalizedHessian_of_convexOn`, `upperLoc_eq_zero_of_convexOn`, `upperLoc_comp_orthMap`, `upperLoc_add_le`, `upperSemicontinuousOn_upperLoc` |
| Section 6: Relation with weak convexity (Propositions 6.2, 6.3) | [WeakConvexity.lean](Papers/arxiv_2605_08491/WeakConvexity.lean) | `minEigenvalue`, `pointwiseWeakConvexity`, `pointwiseWeakConvexity_le_upperLoc`, `upperLoc_le_dim_mul_pointwiseWeakConvexity`, `convexOn_add_half_mul_norm_sq` |
| Section 7: Smooth & $C^{1,1} \setminus C^2$ examples (Subsections 7.1–7.2, Examples 7.1–7.2) | [Examples.lean](Papers/arxiv_2605_08491/Examples.lean) | `smoothBenchmark`, `piecewiseQuad`, `nonconvexKink`, `mixedCurvature` |
| Section 8: Mollification consistency (Proposition 8.1) | [Mollification.lean](Papers/arxiv_2605_08491/Mollification.lean) | `IsMollifier`, `scaledMollifier`, `mollify`, `hessianMatrix_mollify_apply`, `mem_generalizedHessian_of_tendsto_mollify`, `generalizedHessian_add_subset` |
