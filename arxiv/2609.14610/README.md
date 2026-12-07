# Formalization of *Two short proofs of incompatibility for correlation matrices* (`arXiv:2609.14610`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized source: `short_cubature.tex`
(*Two short proofs of incompatibility for correlation matrices*, Cedric Phillips, `arXiv:2609.14610`).

### Note

None. All definitions, lemmas, polynomial and cubature identities, counterexample matrices, and
main theorems in `arXiv:2609.14610` hold as stated and are proved unconditionally in Lean 4 under
standard Lean axioms.

### Minor Editorial Notes

* In the proof of Theorem 4.1 (`short_cubature.tex`, line 208), the
  phrase "using the map map $t \mapsto \sqrt{2}(2t-1)$" contains a duplicated word ("map map");
  the affine standardization map `t ↦ √2 * (2 * t - 1)` is formalized as intended.

## Source & Attribution

- **Title**: *Two short proofs of incompatibility for correlation matrices*
- **Author(s)**: Cedric Phillips
- **Copyright**: Copyright © 2026 Cedric Phillips (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14610 (`arXiv:2609.14610v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This repository contains a complete, unconditional Lean 4 formalization of Cedric Phillips,
*Two short proofs of incompatibility for correlation matrices* (`arXiv:2609.14610`), verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s
and no additional axioms.

### Module Overview

* [`Papers/arxiv_2609_14610.lean`](Papers/arxiv_2609_14610/): top-level umbrella module exporting
  all definitions and theorems.
* [`Papers/arxiv_2609_14610/Reduction.lean`](Papers/arxiv_2609_14610/Reduction.lean) (Section 2):
  * `IsStandardizedLaw F`: probability measures on `ℝ` with finite second moment, mean `0`, and
    variance `1`.
  * `corrMatricesOfMarginal d F` (`S_d^F`): set of `d × d` correlation matrices realized by
    random vectors whose univariate marginals all have distribution `F`, together with elliptope
    inclusion (`corrMatricesOfMarginal_subset_elliptope`, `S_d^F ⊆ P_d`), convexity
    (`convex_corrMatricesOfMarginal`), and principal submatrix closure
    (`submatrix_mem_corrMatricesOfMarginal`).
  * `stdUniformMeasure` and `spearmanMatrices_eq_corrMatricesOfMarginal`: identification of
    `ProbabilityTheory.spearmanMatrices d` (`S_d`) with `corrMatricesOfMarginal d stdUniformMeasure`
    (`S_d^u`) for `u` uniform on `[-√3, √3]`, and evaluation of its fourth moment `9 / 5`.
  * `IsLatentStandardizedFactor` and
    `mem_corrMatricesOfMarginal_iff_exists_latentStandardizedFactor` (**Lemma 2.1**): equivalence between `R ∈ S_d^F` and the existence of an isotropic
    centered random vector `V` in `ℝ^k` with `(A *ᵥ V) j ~ F` for a rank decomposition
    `R = A * Aᵀ` of rank `k`.
  * `blockDiagOne_mem_elliptope_diff_corrMatricesOfMarginal` and
    `exists_mem_elliptope_diff_corrMatricesOfMarginal_of_le` (**Lemma 2.2**):
    block-identity extension `M ↦ diag(M, I_{d-m})` preserving membership in `P_d \ S_d^F`.
* [`Papers/arxiv_2609_14610/UniformDimension11.lean`](Papers/arxiv_2609_14610/UniformDimension11.lean) (Section 3):
  * `reznickRawVecs`, `reznickMults`, `reznickWeights`, `reznickUnitVecs`: Reznick's eleven-vector
    configuration on `ℝ^4`.
  * `reznick_quartic_identity` (`\eqref{eq:reznick}`) and `reznick_cubature_identity`
    (`\eqref{eq:cub11}`): exact polynomial and normalized quartic cubature identities.
  * `reznickCounterexampleMatrix_mem_elliptope` and
    `reznickCounterexampleMatrix_notMem_spearmanMatrices`: proof that the `11 × 11` Gram matrix
    `M = A * Aᵀ` lies in `P_11 \ S_11`.
  * `spearmanMatrices_ne_elliptope_of_le_eleven` (**Theorem 3.1**):
    `S_d ≠ P_d` for every `d ≥ 11`.
* [`Papers/arxiv_2609_14610/ArcsineDimension6.lean`](Papers/arxiv_2609_14610/ArcsineDimension6.lean) (Section 4):
  * `stdArcsineMeasure`, `map_sqrt_two_cos_haarAddCircle_eq_stdArcsineMeasure`,
    `isStandardizedLaw_stdArcsineMeasure`, and `integral_pow_four_stdArcsineMeasure`: the
    standardized arcsine law (`√2 cos Θ` for `Θ` uniform on `[0, 2π)`, equivalently `t ↦ √2(2t - 1)`
    applied to `Beta(1/2, 1/2)`), mean `0`, variance `1`, and fourth moment `3 / 2`.
  * `goldenRatio`, `icosahedronVecs`, `icosahedronUnitVecs`, and
    `icosahedron_cubature_identity` (`\eqref{eq:icos}`): six-diagonal regular icosahedron quartic
    cubature identity on `ℝ^3`.
  * `icosahedronCounterexampleMatrix_mem_elliptope` and
    `icosahedronCounterexampleMatrix_notMem_corrMatricesOfMarginal`: proof that the `6 × 6`
    icosahedral Gram matrix lies in `P_6 \ S_6^F`.
  * `corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_of_le_five`: planar unit-sphere
    realization (`V = √2 • U` for `U` uniform on `S^1 ⊂ ℝ^2`) combined with extreme-point rank
    bounds (`k(k + 1)/2 ≤ d ≤ 5 ⇒ k ≤ 2`) and Krein–Milman, proving `S_d^F = P_d` for all `d ≤ 5`.
  * `corrMatricesOfMarginal_stdArcsineMeasure_eq_elliptope_iff` (**Theorem 4.1**): `S_d^F = P_d ↔ d ≤ 5`.
