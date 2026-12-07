# The Two-Step Spectral Locus of the Octonionic Structure Operator (`arxiv-2610.26613`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergey Grigorian, *The two-step spectral locus of the octonionic structure operator* (`arXiv:2610.26613v1`), proving the full $56$-dimensional two-step determinant factorization, the real singular locus characterization $\Sigma = Z \cup S$, the general octonion-pair criteria, the exact right-eigenvalue residual minimum, and the explicit genuinely two-step spectral point.

## Source & Attribution

- **Title**: *The two-step spectral locus of the octonionic structure operator*
- **Author(s)**: Sergey Grigorian
- **Copyright**: Copyright © 2026 Sergey Grigorian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.26613 (`arXiv:2610.26613v1`); arXiv math.RA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Status

All compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and examples in Sections 1–4 and Appendices A–B of `arXiv:2610.26613v1` are formalized without `sorry` under standard Lean axioms. Section 5 (`05-conclusion.tex`) is an expository conclusion and higher-level outlook, and Figures 1–2 (`level1-slice-locus.pdf`, `real-locus.pdf`) are illustrative plots of the formalized algebraic loci. No source discrepancies were found (see [Formalization Notes](#formalization-notes)).

## Reusable `PaperLib` Modules

Paper-independent octonionic and quaternionic foundations developed for this formalization live in `PaperLib/`:

| Module | Contents |
| --- | --- |
| `PaperLib.LinearAlgebra.Quaternion.StudyDeterminant` | Real/complex embeddings of quaternionic matrices, the Study determinant (`Matrix.studyDet`), Aitken quaternionic Schur complement, and the $4 \times 4$ diagonal-plus-skew determinant identity (`Matrix.det_diagPlusSkew4`). |
| `PaperLib.Algebra.Octonion.CompactG2` | The compact automorphism group $G_2 = \mathrm{Aut}_{\mathbb{R}}(\mathbb{O})$, Cayley–Dickson triples, transitive $G_2$-action on triples, and standard $G_2$-automorphisms. |
| `PaperLib.Algebra.Octonion.CompactG2Stabilizers` | Pointwise stabilizers $\mathrm{SU}(3)_n$ of an imaginary unit and $K \cong \mathrm{SU}(2)$ of an orthonormal imaginary pair, together with $\mathrm{Sp}(1)$ actions on the orthogonal complement $\hat{B}$. |

## Paper Module Map (`Papers.arxiv_2610_26613`)

Top-level export umbrella: `Papers/arxiv_2610_26613.lean`. All declarations live inside `namespace Papers.arxiv_2610_26613`.

| Module | Summary |
| --- | --- |
| `Invariants.lean` | Invariants $(a_0, x, y, N)$, quaternion basis conventions, and polynomials $p_{\mathbf{1}}$, $\tilde{p}_{\mathbf{1}}$, $E_8$, $\hat{q}$, $\check{q}$. |
| `StructureOperator.lean` | Octonion conventions, $W = \mathbb{O} \otimes_{\mathbb{R}} V$, structure operator $h$, $G_2$-equivariance, spectral levels, two-step pencil $P_{\mathbf{a}}$, and the two-parameter family $h_{\alpha,\beta}$. |
| `RealSpectrum.lean` | $G_2$-isotypic decomposition of $W$ and the level-$0$ real spectrum $\{-7, -4, r_-, 0, r_+\}$. |
| `SU3Branching.lean` | Complex slice $\mathbb{C}_{\hat{n}}$, slice pencil $H_{n,Q}$, $\mathrm{SU}(3)_n$-equivariance, and the $\mathbf{1}^{\oplus 4}$ and $\mathbf{6}^{\oplus 4}$ summands. |
| `SU3Decomposition.lean` | The $\mathbf{8}^{\oplus 2}$ and $\mathbf{12}$ summands and the full $\mathrm{SU}(3)_n$ decomposition of $W$. |
| `OneStepSpectrum.lean` | Level-$1$ one-step right spectrum in each complex slice ($p_{\mathbf{1}}(\mu, Q) = 0$ or $(\mu + 2)^2 + Q^2 = 4$) and the $|p_{\mathbf{6}}|^2 = E_8$ identity. |
| `TwoStepPencil.lean` | Frame splittings, projections $\Pi_\pm$, Gram–Schmidt adapted frames, reduction to $P_{\mathbf{a}}$, $O(2)$ action, realizability, sign twist, and half-space splitting. |
| `SectorDecomposition.lean` | Quaternion sum identities, $\mathrm{SU}(2)$ branching, basis-independent tensors $\varepsilon_\gamma$ and $w_{X,\gamma}$, and the $16 + 12 + 28$ sector decomposition $W = W_{\mathbf{1}} \oplus W_{\mathbf{3}} \oplus W_{\mathbf{4}}$. |
| `SectorInvariants.lean` | Quaternionic commutant $\mathrm{End}_K(W_{\mathbf{4}}) \cong M_7(\mathbb{H})$, sector determinant factorization $\det P_{\mathbf{a}} = D_{\mathbf{1}} D_{\mathbf{3}} D_{\mathbf{4}}$, and $O(2)$-invariance/polynomiality in $(a_0, x, y)$. |
| `FixedSectorSchur.lean` | Explicit $16 \times 16$ fixed-sector block operators and $12 + 4$ Schur complement reduction to a $4 \times 4$ diagonal-plus-skew matrix. |
| `FixedSectorDeterminant.lean` | Polynomial-matrix evaluation of the fixed-sector Schur determinant yielding $Q_{14}(a_0, x, y)$ and exact kernel computation at $\mathbf{a}_*$. |
| `FixedSector.lean` | Fixed-sector normal form on $W_{\mathbf{1}}$, determinant $\det(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) = N Q_{14}(a_0, x, y)$, locus $Z$, and kernel properties. |
| `ThreeSector.lean` | Label actions on $w_{X,\gamma}$, reduction $P_{\mathbf{a}}|_{W_{\mathbf{3}}} \cong I_{\mathfrak{su}(2)} \otimes P_{\mathbf{3}}$, determinant $p_{\mathbf{3}}^3$, and kernel dimensions on the $3$-sphere $S$. |
| `FaceLemma.lean` | $\mathrm{SU}(3) \to \mathrm{SU}(2)$ branching and the face lemma $\ker P_{\mathbf{a}} \ne 0 \iff \ker(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) \ne 0$ on $\{a_3 = 0\}$. |
| `FourSectorPolys.lean` | Explicit $7 \times 7$ quaternionic matrix $M_h$, polynomial $Q_{12}(a_0, x, y)$, sum-of-squares decomposition, and strict positivity $Q_{12} > 0$. |
| `FourSectorReducedDet.lean` | Reduced-slice ($a_2 = 0$) Study determinant evaluation $\mathrm{Sdet}(M_h - \hat{q} I_7) = N Q_{12}$ via Aitken Schur complements. |
| `FourSectorStudyDet.lean` | Full $O(2)$-invariant Study determinant $\mathrm{Sdet}(M_h - \hat{q} I_7) = N Q_{12}(a_0, x, y)$ and strict positivity for $a_3 \ne 0$. |
| `FourSector.lean` | Quaternionic coordinates $\Psi_\gamma$ and $\mathcal{J}$ on $W_{\mathbf{4}}$, identification with $M_h - \hat{q} I_7$, determinant $N^2 Q_{12}^2$, and invertibility for $a_3 \ne 0$. |
| `SpectralLocus.lean` | Full determinant $\det_{56} P_{\mathbf{a}} = N^6 Q_{14} (N + 4a_0)^3 Q_{12}^2$, real locus $\Sigma = Z \cup S$, one-step specialization, general pairs, residual minimization, genuinely two-step point $(\lambda_1^*, \lambda_2^*)$, and canonical non-vacuity witness. |

## Paper-to-Lean Correspondence

| Paper label (`arXiv:2610.26613v1`) | Lean declaration(s) |
| --- | --- |
| `def:octonion-conventions`, `def:space-w`, `def:operator-h` | `octRe`, `octIm`, `octAssociator`, `spaceWEquiv`, `structureOp` (`StructureOperator.lean`) |
| `prop:equivariance` | `structureOp_isSymmetric`, `structureOp_g2Act` (`StructureOperator.lean`) |
| `def:levels`, `def:two-step-pencil`, `rem:family` | `realSpectrum`, `rightSpectrum`, `HasTwoStepSolution`, `twoStepPencil`, `structureOpFamily`, `affine_mem_realSpectrumFamily_iff`, `affine_mem_rightSpectrumFamily_iff`, `ker_structureOpFamily_twoStepPencil_eq` (`StructureOperator.lean`) |
| `prop:real-spectrum` | `realSpectrum_eq`, `ker_structureOp_sub_smul_eq`, `finrank_ker_structureOp_sub_smul` (`RealSpectrum.lean`) |
| `prop:level1-spectrum` | `mem_rightSpectrum_slice_iff`, `sliceLocus_even`, `sliceLocus_real_points`, `det_comp1Matrix`, `det_comp6Matrix`, `norm_sq_p6Poly` (`OneStepSpectrum.lean`) |
| `prop:general-reduction` | `exists_adapted_frame`, `twoStepOp_eq_twoStepPencil`, `reducedCoords_zero_eq`, `invN_reducedCoords`, `invY_reducedCoords_intrinsic`, `g2Act_conj_twoStepPencil`, `planeStabMat_surjective` (`TwoStepPencil.lean`) |
| `prop:realizability`, `prop:sign-twist`, `prop:halves` | `reducedCoords_surjective`, `exists_twoStepOp_eq_twoStepPencil`, `twoStepPencil_eq_sign_twist`, `twoStepPencil_eq_halves`, `twoStepPencil_reducedCoords_eq_halves` (`TwoStepPencil.lean`) |
| `lem:su2-branching`, `thm:sectors` | `sum_qBasis_mul_mul_star`, `finrank_sectorW1`, `finrank_sectorW3`, `finrank_sectorW4`, `sectorsEquiv`, `twoStepPencil_mapsTo_sectorW1`, `twoStepPencil_mapsTo_sectorW3`, `twoStepPencil_mapsTo_sectorW4` (`SectorDecomposition.lean`); `commutant_sectorW4_iff`, `det_sectorW4_eq_sq_studyDet` (`SectorInvariants.lean`) |
| `prop:sector-invariants` | `det_twoStepPencil_eq_mul`, `detW1_o2Act`, `detW3_o2Act`, `detW4_o2Act`, `exists_poly_detW1`, `exists_poly_detW3`, `exists_poly_detW4` (`SectorInvariants.lean`) |
| `prop:w1-normal-form`, `lem:fixed-sector-h` | `w1NormalForm`, `scalarPart_w1NormalForm`, `structureOp_w1NormalForm`, `pencilW1_conj_w1NormalForm` (`FixedSector.lean`); `hAA`, `hA0`, `h0A`, `h00`, `PAAInv`, `det_PAA` (`FixedSectorSchur.lean`) |
| `lem:fixed-sector-schur`, `lem:fixed-sector-polynomial-matrix`, `prop:fixed-sector-q14-determinant` | `schurOp_eq_four_term`, `det_fixedSectorBlockOp_eq_schur`, `det_schurOp_eq` (`FixedSectorSchur.lean`); `Mpol_eq_mul_schurMat`, `det_Mpol_eq_Q14`, `det_fixedSectorBlockOp` (`FixedSectorDeterminant.lean`) |
| `thm:fixed-sector-determinant`, `eq:def-Z` | `detW1_eq`, `locusZ`, `ker_pencilW1_ne_bot_iff` (`FixedSector.lean`) |
| `lem:three-block-label-actions`, `prop:three-block-reduction`, `thm:three-block-determinant` | `octRightMul_wElem`, `structureOp_wElem`, `sectorW3Equiv_pencilW3`, `detW3_eq_p3Poly_pow_three`, `sphereS`, `ker_pencilW3_ne_bot_iff`, `finrank_ker_pencilW3_of_mem_sphereS_ne_zero`, `finrank_ker_pencilW3_zero` (`ThreeSector.lean`) |
| `prop:four-block-form`, `thm:four-block-determinant`, `thm:four-block-positivity` | `pencilW4_fourSectorQuatEquiv`, `detW4_eq_sq_studyDet_MhPencil`, `detW4_eq_sq_invN_mul_Q12`, `p4Val_pos`, `detW4_pos`, `isUnit_pencilW4`, `ker_pencilW4_eq_bot` (`FourSector.lean`); `Q12Poly_eq_sos`, `Q12Poly_pos` (`FourSectorPolys.lean`); `studyDet_MhPencil` (`FourSectorStudyDet.lean`) |
| `lem:su3-to-su2-branching`, `lem:face-lemma` | `su3_modules_inf_sectorW1_ne_bot`, `ker_twoStepPencil_inf_sectorW1_ne_bot`, `ker_pencilW1_ne_bot_iff_of_a3_zero` (`FaceLemma.lean`) |
| `lem:diagonal-skew-determinant` | `Matrix.det_diagPlusSkew4` (`PaperLib.LinearAlgebra.Quaternion.StudyDeterminant`) |
| `thm:two-step-determinant`, `thm:real-locus` | `det_twoStepPencil`, `singularLocusW1_eq`, `singularLocusW3_eq`, `singularLocusW4_subset`, `singularLocus_eq` (`SpectralLocus.lean`) |
| `rem:one-step-specialization` | `Q14Poly_y_zero_eq_p6`, `Q12Poly_y_zero_eq_p6`, `norm_sq_p6Poly_sqrt_pos`, `invariantImageMap_sphereS`, `invariantImageMap_trace_y_zero` (`SpectralLocus.lean`) |
| `cor:general-pairs` | `det_twoStepOp`, `exists_nonzero_twoStep_iff_adapted`, `exists_nonzero_twoStep_iff`, `isUnit_pencilW4_of_linearIndependent_im` (`SpectralLocus.lean`) |
| `cor:neither-product` | `weighted_right_residual`, `right_eigenvalue_residual_min`, `right_eigenvalue_residual_unique_min`, `no_right_eigenvalue_iff_a3_and_w1`, `no_right_eigenvalue_iff_neither_product`, `exists_no_right_eigenvalue_ker_iff` (`SpectralLocus.lean`) |
| `rem:new-spectrum-point` | `lambda1Star`, `lambda2Star`, `finrank_ker_twoStepOp_lambdaStar`, `mul_lambdaStar_not_mem_rightSpectrum`, `mul_lambdaStar_rev_not_mem_rightSpectrum`, `canonical_nonvacuity_example` (`SpectralLocus.lean`) |

## Formalization Notes

Source paper: Sergey Grigorian, *The two-step spectral locus of the octonionic structure operator*, `arXiv:2610.26613v1` (2026).
