# A divided difference identity for a class of multiple integrals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael S. Floater, *"A divided difference identity for a class of multiple integrals"* (`arXiv:2603.18867v1`, submitted 2026-03-19, updated 2026-03-20).

## Source & Attribution

- **Title**: *A divided difference identity for a class of multiple integrals*
- **Author(s)**: Michael S. Floater
- **Copyright**: Copyright © 2026 Michael S. Floater (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.18867 (`arXiv:2603.18867v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and worked examples in Sections 1–6 of `ddvand.tex` (`arXiv:2603.18867v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

- **Section 3 (Partial derivatives of $V(\mathbf{t})$)** — [VandermondeDerivatives.lean](Papers/arxiv_2603_18867/VandermondeDerivatives.lean)
  - Subsection 3.1 (Derivatives of $\omega$): `omegaPoly`, `esymmEval`, `hasDerivAt_esymmEval_sub` / `deriv_esymmEval_sub` (Lemma 1), and `iteratedDeriv_omegaPoly` (Lemma 2).
  - Subsection 3.2 (Pure partial derivatives of $V$): `vandermondeMvPoly`, `partialDeriv`, `iteratedPartialDeriv`, `iteratedPartialDeriv_vandermondeProd_of_injective` / `iteratedPartialDeriv_vandermondeProd_of_injective_succ` (Lemma 3), and `iteratedPartialDeriv_n_vandermondeProd` / `pderiv_iterate_n_vandermondeMvPoly` (Eq. (13), vanishing of the $n$-th pure partial derivative of $V$).
  - Subsection 3.3 (Sums of pure derivatives): `dividedDiff_const_one_eq_zero`, `sum_pderiv_iterate_vandermondeMvPoly_eq_zero`, and `sum_iteratedPartialDeriv_vandermondeProd_eq_zero` (Lemma 4).
  - Subsection 3.4 (Sums of mixed derivatives): `mixedPartialList`, `diffOpE`, `diffOpP`, `diffOp`, Newton-identity annihilator `diffOp_esymmDiffOp_vandermondeMvPoly`, and `diffOpE_vandermondeProd_eq_zero` (Lemma 5).
- **Sections 4–5 (Sum-function chain rule and rectangle integration)** — [RectangleCalculus.lean](Papers/arxiv_2603_18867/RectangleCalculus.lean)
  - Within-domain calculus: `partialDerivWithin`, `partialDerivListWithin`, `partialDerivListWithin_perm`, `subsetPartialWithin`, `diffOpEWithin`, and global bridges `partialDerivListWithin_eq_univ` / `diffOpEWithin_eq_univ`.
  - Section 4 (The sum function): `sumCoord`, `partialDerivWithin_comp_sumCoord`, `partialDerivListWithin_finPrefix_mul_comp_sumCoord`, and `diffOpEWithin_mul_comp_sumCoord` (Lemma 6).
  - Section 5 (Integration on a rectangle): `boxSet`, `rectVertex`, `epsSum`, `rectIntegral`, `rectIntegral_eq_setIntegral`, `rectIntegral_partialDerivListWithin_boxSet` (Lemma 8), `HasZeroPropertyOn`, `HasZeroProperty`, `seqRect`, `seqVertex`, and `rectIntegral_partialDerivListWithin_seqRect_of_zeroPropertyOn` / `rectIntegral_partialDerivListWithin_seqRect_of_zeroProperty` (Lemma 9).
- **Sections 1, 2, 4 (Lemma 7), and 6 (Main identity, divided-difference viewpoint, and proof)** — [MainIdentity.lean](Papers/arxiv_2603_18867/MainIdentity.lean)
  - Section 4 (Vandermonde chain rule): `diffOpEWithin_vandermondeProd_eq_zero`, `vandermondeProd_mul_iteratedDerivWithin_sumCoord` (Lemma 7), and `vandermondeProd_mul_iteratedDeriv_sumCoord_of_isOpen`.
  - Section 1 & Section 6 (Main identity and proof): `yNodes`, `yNodes_eq_sum_sub`, `image_sumCoord_seqRect`, `hasZeroProperty_vandermondeProd_mul_comp_sumCoord`, `neg_one_pow_mul_vandermondeProd_seqVertex`, `rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord` / `setIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord` (Theorem 1), `rectIntegral_vandermondeProd` / `setIntegral_vandermondeProd` (Corollary 1), worked examples `rectIntegral_ddid_n_one`, `rectIntegral_ddid_n_two`, `rectIntegral_vandermondeProd_n_two`, and non-vacuity witness `ddid_nonvacuity_witness_n_two`.
  - Section 2 (Divided-difference viewpoint): `mixMatrix`, `mixMatrixInv`, `mixMatrix_mul_mixMatrixInv`, `mixMatrixInv_mul_mixMatrix`, `xNodesOfY`, `vandermondeProd_yNodes_eq`, `dividedDiff_eq_inv_vandermondeProd_mul_rectIntegral` / `dividedDiff_eq_inv_vandermondeProd_mul_setIntegral`, `dividedDiff_n_two_eq_integral`, and non-vacuity witness `dividedDiff_nonvacuity_witness_n_two`.
- **Umbrella export** — [../arxiv_2603_18867.lean](Papers/arxiv_2603_18867/)
  - Publicly re-exports `VandermondeDerivatives`, `RectangleCalculus`, and `MainIdentity`.
