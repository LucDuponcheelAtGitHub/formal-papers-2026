# Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups (`arXiv:2610.28177v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

> Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao,
> *Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups*, `arXiv:2610.28177v1`.

## Formalization Notes

Formalized version: `arXiv:2610.28177v1`.

All paper declarations live inside `namespace Papers.arxiv_2610_28177`.

## Source & Attribution

- **Title**: *Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups*
- **Author(s)**: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao
- **Copyright**: Copyright © 2026 Yan-Hong Bao, Yi-Zheng Fan, Lili Liao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28177v1 (`arXiv:2610.28177v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, corollary, and worked example from `arXiv:2610.28177v1` is formalized without `sorry` and under standard Lean axioms only:

- **Section 2 (Preliminaries)**: $k$-partite Cayley hypergraphs $\mathrm{k\text{-}Cay}(G, S)$, Bi-Cayley graphs $\mathrm{BiCay}(G, S)$, hypergraph polynomials, enumerative invariants, $\mathrm{2\text{-}Cay}(G, S) \cong \mathrm{BiCay}(G, S)$, linearity vs. non-linearity (Proposition 2.1), tensor all-mode products, E- and Z-eigenpairs/spectra, Qi's orthogonal invariance theorem (Theorem 2.2), symmetric tensor uniqueness via gradient identities (Equations (2.6)–(2.7)), and higher-degree direct-sum forms.
- **Section 3 (Fourier decomposition over finite abelian groups)**: normalized character inner products, Pontryagin annihilator duality ($|S^\perp| = |G / S| = [G : S]$), Fourier expansion of subgroup indicators (Lemma 3.1), linear-form decomposition of $f_K$ (Theorem 3.2), complex direct-sum decomposition under the unitary normalized Fourier block matrix (Theorem 3.3), Fourier representation of the adjacency tensor (Theorem 3.4), and the explicit $\mathbb{Z}_3 \times \mathbb{Z}_3$ example (Example 3.6).
- **Section 4 (Orthogonal Fourier decomposition and E-eigenvalues)**: $\pm 1$-valuedness of annihilator characters when $G / S$ is an elementary abelian $2$-group, orthonormal basis extension and real orthogonal Fourier reduction (Lemma 4.1), explicit E- and Z-spectra of the Fourier-dual hypergraph $\widetilde{K}$, main complex E-spectrum theorem (Theorem 4.2), real Z-spectrum corollary (Corollary 4.3), special cases $S = \{0\}$, $k = 3$ (including $\mathrm{Spec}_E = \mathrm{Spec}_Z$), and $G = \mathbb{Z}_2^m$ with Walsh–Hadamard reduction (Corollary 4.4), and the explicit $\mathbb{Z}_2^3$ ($k = 4$) example (Example 4.5).

## Section-to-Module Mapping

All declarations below are qualified under `Papers.arxiv_2610_28177`.

| Source Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sections 2–4 core objects | [`Defs.lean`](Papers/arxiv_2610_28177/Defs.lean) | `Hypergraph.kCay`, `Hypergraph.kCayFourier`, `SimpleGraph.biCay`, `Hypermatrix.allModeMatrixProd`, `Hypermatrix.specE`, `Hypermatrix.specZ`, `MvPolynomial.rectLinearSubst`, `MvPolynomial.IsDirectSum`, `AddChar.normalizedFourierBlock`, `AddChar.rootOfUnitySums`, `Matrix.walshHadamardMatrix`, `AddCommGroup.IsElementaryAbelianTwoGroup` |
| Section 2 (Proposition 2.1, Theorem 2.2, Equations (2.6)–(2.7)) | [`Preliminaries.lean`](Papers/arxiv_2610_28177/Preliminaries.lean) | `Hypergraph.kCay_vertexSet_ncard`, `Hypergraph.kCay_edgeSet_ncard`, `Hypergraph.kCay_two_iso_biCay`, `Hypergraph.kCay_bot_three_isLinear`, `Hypergraph.not_kCay_isLinear_of_four_le`, `Hypermatrix.qi_orthogonal_invariance_specE`, `Hypermatrix.qi_orthogonal_invariance_specZ`, `Hypergraph.isEEigenpair_adjTensor_iff_pderiv` |
| Sections 3.1 & 4 (Equation (3.4), Lemma 3.1, Walsh–Hadamard orthogonality) | [`AbelianFourier.lean`](Papers/arxiv_2610_28177/AbelianFourier.lean) | `AddChar.fourierInnerProd_self_eq`, `AddSubgroup.orthogonalAnnihilatorAddEquivQuotient`, `AddSubgroup.indicator_eq_fourier_sum`, `AddChar.normalizedFourierBlock_mul_conjTranspose`, `AddCommGroup.isElementaryAbelianTwoGroup_iff_exists_addEquiv_pi_zmod_two`, `AddChar.walshCharEquiv`, `Matrix.walshHadamardMatrix_mul_transpose` |
| Section 3.2 (Theorems 3.2–3.4, Example 3.6) | [`FourierDecomposition.lean`](Papers/arxiv_2610_28177/FourierDecomposition.lean) | `Hypergraph.poly_kCay_eq_fourier_linearForm`, `Hypergraph.linearSubst_poly_kCay`, `Hypergraph.kCay_poly_isDirectSum`, `Hypergraph.allModeMatrixProd_adjTensor_kCay`, `Hypergraph.exThreeDirectSum_linearSubst_explicit`, `Hypergraph.exThreeDirectSum_isDirectSum` |
| Section 4 (Lemma 4.1) | [`OrthogonalReduction.lean`](Papers/arxiv_2610_28177/OrthogonalReduction.lean) | `AddChar.realOrthogonalFourierMatrix`, `AddChar.realOrthogonalFourierBlock`, `Hypergraph.linearSubst_poly_kCay_realOrthogonal`, `Hypergraph.allModeMatrixProd_adjTensor_kCay_realOrthogonal`, `Hypergraph.specE_adjTensor_kCay_eq_smul`, `Hypergraph.specZ_adjTensor_kCay_eq_smul` |
| Section 4 dual spectra ($\widetilde{K}$, $k = 3$) | [`DualSpectrum.lean`](Papers/arxiv_2610_28177/DualSpectrum.lean) | `Hypergraph.specE_adjTensor_kCayFourier`, `Hypergraph.specZ_adjTensor_kCayFourier`, `Hypergraph.specE_eq_specZ_adjTensor_kCayFourier_three`, `Hypergraph.specE_adjTensor_kCayFourier_three` |
| Section 4 (Theorem 4.2, Corollaries 4.3–4.4, Example 4.5) | [`MainSpectrum.lean`](Papers/arxiv_2610_28177/MainSpectrum.lean) | `Hypergraph.specE_adjTensor_kCay`, `Hypergraph.specZ_adjTensor_kCay`, `Hypergraph.specZ_adjTensor_kCay_bot`, `Hypergraph.specE_eq_specZ_adjTensor_kCay_three`, `Hypergraph.linearSubst_poly_kCay_walshHadamard`, `Hypergraph.specE_adjTensor_kCay_pi_zmod_two`, `Hypergraph.exFour_specE`, `Hypergraph.exFour_specZ` |

## Umbrella Export

- [`Papers/arxiv_2610_28177.lean`](Papers/arxiv_2610_28177/) imports and publicly re-exports all modules listed above.
