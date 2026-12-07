# Octonionic Structure Operator and Its Right Spectrum (`arXiv:2606.08299v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Octonionic structure operator and its right spectrum*
- **Author(s)**: Sergey Grigorian
- **Copyright**: Copyright © 2026 Sergey Grigorian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.08299 (`arXiv:2606.08299v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, lemmas, propositions, theorems, and corollaries of Sergey Grigorian's paper *Octonionic structure operator and its right spectrum* (`arXiv:2606.08299v1`, compiled source `octo-evalue.tex`) in Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib`. Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

For a $7$-dimensional Euclidean space $V$ equipped with a linear isometry `iso : V ≃ₗᵢ[ℝ] imaginary ℝ`, the octonionic extension $W = \mathbb{O} \otimes_{\mathbb{R}} V$ (`octW V`) carries left and right octonion multiplication (`leftMulW`, `rightMulW`), a diagonal $G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$ action (`diagAction`), and the canonical structure operator $h : W \to W$ (`structureOp iso`). The formalization establishes:

1. Self-adjointness and $G_2$-equivariance of $h$, and the $2$-dimensionality of the $G_2$-invariant self-adjoint subspace $\mathcal{M}^{G_2}_{\mathrm{sa}}$ of endomorphisms of left octonionic multiplication type.
2. Irreducibility of the five orthogonal $G_2$-summands $W = \mathbf{1} \oplus \mathbf{7}_{\mathrm{re}} \oplus \mathbf{7}_{\mathrm{im}} \oplus \mathbf{14} \oplus \mathbf{27}$, the Schur commutant equivalence $\mathrm{End}_{G_2}(W) \simeq_{\mathbb{R}} \mathbb{R} \times M_2(\mathbb{R}) \times \mathbb{R} \times \mathbb{R}$, the master component formula for $h$, and its ordinary real spectrum
   $$\mathrm{Spec}_{\mathbb{R}}(h) = \left\{-7, -4, 0, \frac{1-\sqrt{33}}{2}, \frac{1+\sqrt{33}}{2}\right\}$$
   with multiplicities $1, 14, 27, 7, 7$.
3. Reduction of the octonionic right-eigenvalue problem $h(\hat{w}) = \hat{w}\lambda$ on a complex slice $\mathbb{C}_{\hat{u}} = \mathbb{R} \oplus \mathbb{R}\hat{u}$ ($\lambda = \mu + Q\hat{u}$) to the ordinary real eigenvalue problem for $H_{u,Q} = h - Q R_{\hat{u}}$ (`opH`), together with $\mathrm{SU}(3) \simeq \mathrm{Stab}_{G_2}(\hat{u})$ equivariance and the orthogonal isotypic decomposition
   $$W \cong \mathbf{1}^{\oplus 4} \oplus \mathbf{6}^{\oplus 4} \oplus \mathbf{8}^{\oplus 2} \oplus \mathbf{12}.$$
4. Blockwise spectral computation on all four $\mathrm{SU}(3)$-blocks: trivial non-real spectrum on $\mathbf{12}$ and $\mathbf{6}^{\oplus 4}$, the quartic curve $p_{\mathbf{1}}(\mu, Q) = 0$ on $\mathbf{1}^{\oplus 4}$, and the circle $(\mu + 2)^2 + Q^2 = 4$ on $\mathbf{8}^{\oplus 2}$.
5. Classification of the slice and full $G_2$-invariant octonionic right spectrum $\mathrm{Spec}_{\mathrm{right}}(h)$, the three locus intersection points $(0,0)$ and $(-5/2, \pm\sqrt{15}/2)$, the two disjoint quartic branches, the $G_2$-invariant trace--norm equations, and exact eigenspace descriptions and dimensions ($1, 8, 9$, and $1, 14, 27, 7, 7$).

## Module Architecture

- `Papers/arxiv_2606_08299.lean` — Top-level umbrella module re-exporting all 11 sub-modules.
- `Papers/arxiv_2606_08299/OctonionFano.lean` — Fano orthonormal frame `fanoBasis` on $\mathrm{Im}\,\mathbb{O}$, octonion multiplication table, cross product, Bryant contraction identity, coassociative $4$-form $\psi$, and $G_2$ reflection automorphisms.
- `Papers/arxiv_2606_08299/SU3Stabilizer.lean` — Slice complex structure $J_u$ on $u^\perp \subset \mathrm{Im}\,\mathbb{O}$ and group isomorphism $\mathrm{Stab}_{G_2}(\hat{u}) \simeq^* \mathrm{SU}(3)$.
- `Papers/arxiv_2606_08299/StructureOperator.lean` — $W = \mathbb{O} \otimes_{\mathbb{R}} V$, $L_a$, $R_a$, diagonal $G_2$-action, $h$ (`structureOp`), self-adjointness, $G_2$-equivariance, and $\dim \mathcal{M}^{G_2}_{\mathrm{sa}} = 2$.
- `Papers/arxiv_2606_08299/G2Contractions.lean` — $G_2$-equivariant contractions $\varphi \lrcorner A$ (`crossContract`) and $\psi \lrcorner A$ (`psiContract`) on $\mathrm{End}(V)$.
- `Papers/arxiv_2606_08299/G2Decomposition.lean` — Orthogonal $G_2$-invariant decomposition $W = \mathbf{1} \oplus \mathbf{7}_{\mathrm{re}} \oplus \mathbf{7}_{\mathrm{im}} \oplus \mathbf{14} \oplus \mathbf{27}$ and projections.
- `Papers/arxiv_2606_08299/G2Irreducibility.lean` — $G_2$-irreducibility of all five summands and Schur commutant algebra equivalence.
- `Papers/arxiv_2606_08299/RealSpectrum.lean` — Master formula for $h$, action on irreducible $G_2$-summands, and real spectrum with multiplicities.
- `Papers/arxiv_2606_08299/SU3Reduction.lean` — Operator $H_{u,Q}$, right-eigenvalue reduction, $\mathrm{SU}(3)$-equivariance, $\mathrm{SU}(3)$-modules $\mathbf{1}, \mathbf{6}, \mathbf{8}, \mathbf{12}$, $G_2 \to \mathrm{SU}(3)$ branching, and orthogonal block decomposition of $W$.
- `Papers/arxiv_2606_08299/BlocksOneTwelve.lean` — $\mathbf{12}$-block and $\mathbf{1}^{\oplus 4}$-block matrices, quartic characteristic polynomial, and $1$-dimensional kernel vector $v_1(\mu, Q)$.
- `Papers/arxiv_2606_08299/BlocksSixEight.lean` — Complexified $\mathbf{6}^{\oplus 4}$-block matrix, non-vanishing for $Q \neq 0$, $\mathbf{8}^{\oplus 2}$-block matrix, circle locus, and $8$-dimensional eigenspace embedding.
- `Papers/arxiv_2606_08299/RightSpectrum.lean` — Slice and full octonionic right spectrum, locus intersections and branch separation, trace--norm characterization, eigenspace dimensions, and concrete non-vacuity witness.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2606_08299`.

| Paper Reference (`octo-evalue.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Lemma `lem:G2-stabilizer-SU3` (L279–281) | `imagStabilizerEquivSU3` | `SU3Stabilizer` |
| Definition of $W, L_a, R_a, h$ (L310–440) | `octW`, `leftMulW`, `rightMulW`, `structureOp` | `StructureOperator` |
| Proposition `prop:h-selfadjoint-equivariant` (L462–464) | `structureOp_isSymmetric`, `structureOp_diagAction`, `structureOp_comm_diagAction` | `StructureOperator` |
| Proposition `prop:M-two-dimensional` (L557–559) | `leftMultG2InvariantSA`, `leftMultG2InvariantSA_eq_span`, `leftMultG2InvariantSAEquiv`, `finrank_leftMultG2InvariantSA` | `StructureOperator` |
| Remark `eq:invariant-two-plane-hab` (L592–614) | `structureOpFamily`, `structureOpFamily_eq_swap`, `structureOpFamily_mem_leftMultG2InvariantSA` | `StructureOperator` |
| Complex-structure formula `eq:hcxstruct` (L624–638) | `structureOp_tensorOfReal_eq_sum` | `StructureOperator` |
| $G_2$-decomposition of $W$ (L371–391) | `g2Rep1`, `g2Rep7Real`, `g2Rep7Imag`, `g2Rep14`, `g2Rep27`, `g2Rep_isInternal` | `G2Decomposition` |
| Schur reduction (L656–671) | `IsG2Irreducible`, `g2CommutantEquiv`, `g2Commutant_block_form`, `finrank_g2Commutant` | `G2Irreducibility` |
| Lemma `lem:h-master` (L705–737) | `structureOp_master`, `realPart_structureOp`, `imagEndPart_structureOp`, `inner_realPart_structureOp_of_basis`, `inner_imagEndPart_structureOp_of_basis` | `RealSpectrum` |
| Lemma `lem:h-block-computation` (L860–887) | `structureOp_on_g2Rep1`, `structureOp_on_g2Rep14`, `structureOp_on_g2Rep27`, `structureOp_on_g2Rep7`, `g2CommutantEquiv_structureOp` | `RealSpectrum` |
| Theorem `thm:real-spectrum` (L1095–1120) | `realSpectrum_structureOp`, `hasEigenvalue_structureOp_iff`, `finrank_ker_structureOp_neg_seven`, `finrank_ker_structureOp_neg_four`, `finrank_ker_structureOp_zero`, `finrank_ker_structureOp_realEigMinus`, `finrank_ker_structureOp_realEigPlus` | `RealSpectrum` |
| Definition of $H_{u,Q}$ (`eq:Hua-def`, L1199–1201) | `opH`, `opH_isSymmetric_iff_zero` | `SU3Reduction` |
| Proposition `prop:right-eigenvalue-reduction` (L1205–1226) | `opH_eq_eigenvalue_iff`, `ker_structureOp_sub_rightMulW_eq`, `ker_structureOp_sub_rightMulW_ne_bot_iff` | `SU3Reduction` |
| Proposition `prop:Hua-su3-equivariant` (L1268–1274) | `opH_imagStabilizer_comm`, `opH_comp_diagAction` | `SU3Reduction` |
| Definition of $\mathbf{1}, \mathbf{6}, \mathbf{8}, \mathbf{12}$ (L1342–1350) | `su3Line`, `su3SixV`, `su3EightSymm`, `su3EightSkew`, `su3TwelveSymm` | `SU3Reduction` |
| Proposition `prop:G2-to-SU3-branching` (L1377–1386) | `g2Rep7Real_eq_sup`, `g2Rep7Imag_eq_sup`, `g2Rep14_eq_sup`, `g2Rep27_eq_sup` | `SU3Reduction` |
| Lemma `lem:8-to-8` (L1478–1497) | `omegaEnd`, `omegaEnd_inner`, `omegaEnd_mem_su3EightSkew`, `omegaEndEquiv` | `SU3Reduction` |
| Proposition `prop:W-su3-decomposition` (L1547–1554) | `su3Summand`, `su3Summand_isOrtho`, `su3Block_sup_eq_top`, `su3Block_isInternal`, `diagAction_image_su3Summand` | `SU3Reduction` |
| Lemma `lem:twelve-block` (L1662–1671) | `opH_on_su3BlockTwelve`, `opH_comp_opH_on_su3BlockTwelve`, `eq_zero_of_opH_eq_smul_su3BlockTwelve`, `ker_opH_inf_su3BlockTwelve_eq_bot` | `BlocksOneTwelve` |
| Remark `rem:one-block-basis-not-orthonormal` (L1741–1764) | `etaVec`, `inner_etaVec_eq_zero`, `norm_sq_oneBlock_lincomb`, `etaBasis` | `BlocksOneTwelve` |
| Lemma `lem:one-block` (L1766–1801) | `oneBlockRuMatrix`, `oneBlockMatrix`, `opH_oneBlock_coords`, `opH_etaBasis_eq_mulVec`, `opH_restrict_su3BlockOne_toMatrix` | `BlocksOneTwelve` |
| Corollary `cor:one-block-quartic` (L1979–1994) | `quarticPoly`, `det_oneBlockMatrix_sub_smul`, `quarticPoly_zero_Q`, `exists_nonzero_mem_su3BlockOne_opH_iff` | `BlocksOneTwelve` |
| Lemma `lem:six-block` (L2093–2148) | `sixBlockMatrix`, `opH_sixBlock_sub`, `opH_sixBlock_eq_smul_iff`, `sixBlockMatrix_mulVec_eq_zero_iff` | `BlocksSixEight` |
| Corollary `cor:six-block-no-nonreal` (L2243–2249) | `sixBlockPoly`, `det_sixBlockMatrix_sub_smul`, `sixBlockPoly_ne_zero_of_ne_zero`, `eq_zero_of_opH_eq_smul_su3BlockSix`, `ker_opH_inf_su3BlockSix_eq_bot` | `BlocksSixEight` |
| Lemma `lem:eight-block` (L2327–2351) | `eightBlockMatrix`, `rightMulW_su3EightSymm`, `rightMulW_omegaEnd`, `opH_eightBlock` | `BlocksSixEight` |
| Corollary `cor:eight-block-quadratic` (L2439–2452) | `circlePoly`, `circlePoly_eq`, `det_eightBlockMatrix_sub_smul`, `exists_nonzero_mem_su3BlockEight_opH_iff` | `BlocksSixEight` |
| Theorem `thm:right-spectrum-main` (L2507–2539) | `rightEigenspace`, `isRightEigenvalue`, `sliceOct`, `sliceRightSpectrum_iff`, `sliceRightSpectrum_set_eq`, `sliceRightSpectrum_nonreal_iff` | `RightSpectrum` |
| Remark `rem:loci-geometry` (L2774–2796) | `quarticPoly_and_circlePoly_iff`, `quarticPoly_discriminant_nonneg`, `quarticPoly_two_branches` | `RightSpectrum` |
| Corollary `cor:full-right-spectrum` (L2798–2823) & Section 8 (L3086–3101) | `rightSpectrum`, `rightSpectrum_algAut_invariant`, `rightSpectrum_mem_iff_exists_unitV`, `rightSpectrum_mem_iff_radial`, `rightSpectrum_mem_iff_exists_unitImag`, `rightSpectrum_mem_iff_traceNorm` | `RightSpectrum` |
| Corollary `cor:right-eigenspace-dimensions` (L2908–3016) | `rightEigenspace_quartic_only`, `finrank_rightEigenspace_quartic_only`, `rightEigenspace_circle_only`, `finrank_rightEigenspace_circle_only`, `rightEigenspace_intersection_eq_sup`, `finrank_rightEigenspace_intersection`, `finrank_rightEigenspace_neg_seven`, `finrank_rightEigenspace_neg_four`, `finrank_rightEigenspace_zero`, `finrank_rightEigenspace_realEigMinus`, `finrank_rightEigenspace_realEigPlus` | `RightSpectrum` |
| Non-vacuity witness on $\mathrm{Im}\,\mathbb{O}$ | `nonvacuity_rightSpectrum` | `RightSpectrum` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2606_08299'
```

## Formalization Notes

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries in
`octo-evalue.tex` (`arXiv:2606.08299v1`, *Octonionic structure
operator and its right spectrum* by Sergey Grigorian) were verified and formalized without
mathematical discrepancies.
