# A pyramid with a Ramsey base is Ramsey (`arXiv:2608.09649v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kenneth Moore, *A pyramid with a Ramsey base is Ramsey*
(`arXiv:2608.09649v1`, August 2026; submitted `2026-08-10`, updated `2026-08-11`).

## Formalization Notes

None.

All compiled statements and proof constructions in Kenneth Moore, *A pyramid with a Ramsey base is
Ramsey* (`pyramids_ramsey.tex`, `arXiv:2608.09649v1`, August 2026) formalize faithfully as
stated.

## Source & Attribution

- **Title**: *A pyramid with a Ramsey base is Ramsey*
- **Author(s)**: Kenneth Moore
- **Copyright**: Copyright © 2026 Kenneth Moore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.09649 (`arXiv:2608.09649v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Source & Version Scope

- **Source version**: `arXiv:2608.09649v1` (August 2026; submitted `2026-08-10`, updated
  `2026-08-11`; `pyramids_ramsey.tex`).
- **Mathematical scope & axioms**: Every compiled definition, lemma, theorem, and proof construction
  in Sections 1–3 of `pyramids_ramsey.tex` is formalized unconditionally in Lean using only
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `sorry`s and no custom
  axioms. The two competing open classification conjectures of Section 1 (Conjecture 1.1) are
  represented as explicit `Prop` predicates (`Set.SphericalRamseyConjecture` and
  `Set.SubtransitiveRamseyConjecture`), and their conditional consequences are proved explicitly
  as hypotheses on theorems under standard Lean axioms.

## Module Overview

| File | Mathematical content |
|:--- |:--- |
| `Papers/arxiv_2608_09649.lean` | Public umbrella exporting all paper modules. |
| `Papers/arxiv_2608_09649/Preliminaries.lean` | Zero-padding embedding `ℝ^m →ₗᵢ[ℝ] ℝ^n` (`castLEEmb`), triple $L^2$ equivalence (`tripleProdEquiv`), upward dimension monotonicity (`euclideanArrow_of_dim_le`), Section 1 conjectures (Conjecture 1.1), and Section 2 classical theorems (Theorem 2.1, Theorem 2.2, Lemma 2.3). |
| `Papers/arxiv_2608_09649/Pyramid.lean` | Section 3 coordinate reduction, lifted catcher simplex `S`, product `P = B₁ ×₂ S`, apex points `A`, fibers `P_i`, distance identities, fiber–apex congruences, `r`-color induction, and main Theorem 1.2 (`isEuclideanRamsey_insert_of_not_mem_affineSpan`). |
| `Papers/arxiv_2608_09649/Examples.lean` | Concrete non-simplicial 3D square pyramid witness (`squarePyramid3D`), 4D regular simplex extension (`basisSimplexPyramid4D`), and unconditional 4-coloring sharpness witness (`not_isEuclideanRamsey_insert_collinearApex`) when `z ∈ affineSpan ℝ B`. |

## Source-to-Lean Correspondence

| Paper item (`pyramids_ramsey.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1 definition of Ramsey set | `Set.IsEuclideanRamsey` (`PaperLib.Combinatorics.EuclideanRamsey.Basic`) |
| Conjecture 1.1 (parts A & B) | `Set.SphericalRamseyConjecture`, `Set.SubtransitiveRamseyConjecture`, `Papers.arxiv_2608_09649.pyramid_of_sphericalRamseyConjecture`, `Papers.arxiv_2608_09649.isSpherical_of_subtransitiveRamseyConjecture`, `Papers.arxiv_2608_09649.ramsey_conjectures_comparison` |
| Theorem 1.2 | `Papers.arxiv_2608_09649.isEuclideanRamsey_insert_of_not_mem_affineSpan` |
| Theorem 2.1 (Product theorem) | `Papers.arxiv_2608_09649.product_isEuclideanRamsey` |
| Theorem 2.2 (Simplex theorem) | `Papers.arxiv_2608_09649.simplex_isEuclideanRamsey` |
| Lemma 2.3 (Finite witness lemma) | `Papers.arxiv_2608_09649.exists_finite_euclideanArrow_witness` |
| Section 3, eq. (1) (finite witness `C`) | `Papers.arxiv_2608_09649.exists_finite_euclideanArrow_witness` |
| Section 3, eq. (2) (orthogonal-height distances) | `Papers.arxiv_2608_09649.pyramidCoordTarget`, `Papers.arxiv_2608_09649.pyramidCoordTarget_dist_sq`, `EuclideanGeometry.exists_orthogonal_height_embedding` |
| Section 3, simplex `S`, product `P`, apexes `A`, fibers `P_i` | `Papers.arxiv_2608_09649.pyramidCatcherVec`, `Papers.arxiv_2608_09649.pyramidCatcherSimplex`, `Papers.arxiv_2608_09649.pyramidCatcherVec_linearIndependent`, `Papers.arxiv_2608_09649.pyramidCatcherSimplex_isEuclideanRamsey`, `Papers.arxiv_2608_09649.pyramidBaseProd`, `Papers.arxiv_2608_09649.pyramidBaseProd_isEuclideanRamsey`, `Papers.arxiv_2608_09649.pyramidApex`, `Papers.arxiv_2608_09649.pyramidApexSet`, `Papers.arxiv_2608_09649.pyramidApexSet_areCongruent`, `Papers.arxiv_2608_09649.pyramidFiber` |
| Section 3, eq. (3) & eq. (4) (fiber–apex distances & congruence) | `Papers.arxiv_2608_09649.pyramidFiber_apex_dist_sq`, `Papers.arxiv_2608_09649.pyramidFiber_insert_apex_areCongruent` |
| Section 3, `r`-color induction & global isometry extension | `Papers.arxiv_2608_09649.isEuclideanRamsey_insert_of_not_mem_affineSpan`, `EuclideanGeometry.exists_affineIsometryEquiv_extending_congruence` |

## Reusable Infrastructure

Foundational metric-space and Hilbert-space Euclidean Ramsey theory developed alongside this
formalization lives in `PaperLib.Combinatorics.EuclideanRamsey` (`Basic`, `Compactness`,
`Simplex`, and `Conjectures`).
