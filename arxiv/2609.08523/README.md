# Formalization of `arXiv:2609.08523v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Arithmetic triangular structures in the transfer-matrix of finite Kronig-Penney models*
- **Author(s)**: Lidia Aceto, Pietro Antonio Grassi, Helmuth Robert Malonek
- **Copyright**: Copyright © 2026 Lidia Aceto, Pietro Antonio Grassi, Helmuth Robert Malonek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.08523 (`arXiv:2609.08523v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, lemmas, corollaries, and proofs across Sections 1–4 and Appendices A–B of `arXiv:2609.08523v1`, isolated inside `namespace Papers.arxiv_2609_08523` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix (Fin 2) (Fin 2) R`, `Polynomial.Chebyshev.U`, `PowerSeries R`, `ascPochhammer`, `CliffordAlgebra (TauCeti.realCliffordForm 0 m)`, and `MvPolynomial.homogeneousSubmodule`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Section-to-Module Mapping

| Source Section | Content | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Section 2 (Eqs. 1–11, Prop. 1) | Unit-cell transfer matrix $M$, trace, determinant, Cayley–Hamilton recurrence, Chebyshev $U_n$ representation, unified single-sum expansion | `Papers/arxiv_2609_08523/TransferMatrix.lean` | `transferMatrix`, `transferMatrix_trace`, `transferMatrix_det`, `transferMatrix_cayley_hamilton`, `transferMatrixEntry11_succ_recurrence`, `transferMatrixEntry11_chebyshev`, `transferMatrixField_pow_zero_zero_chebyshev`, `transferMatrixEntry11_unified_sum` |
| Section 3 & Section 4 (Eqs. 12–17, Props. 2–3) | Ordinary generating function $G(t) = (1 - \beta t) / (1 - (\alpha + \beta) t + (\alpha \beta + 1) t^2)$ (formal and analytic), Pascal simplification, bivariate polynomial $P_N(\alpha, \beta)$ | `Papers/arxiv_2609_08523/GeneratingFunction.lean` | `transferMatrixEntry11OGF`, `transferMatrixCharacteristicPoly`, `transferMatrixEntry11OGF_eq`, `transferMatrixEntry11OGF_eq_inv`, `hasSum_transferMatrixEntry11_eq_div`, `unifiedBracket_pascal`, `transferMatrixEntry11_bivariate` |
| Section 4 & Appendix B (Eqs. 18–20, 26–32, Table 1) | Rising factorials, Chu–Vandermonde convolution, $\dim_{\mathbb{R}} \mathcal{H}_k(\mathbb{R}^m) = (m)_k / k!$, HAGN $T_s^k(m)$, partition of unity, odd-$m$ arrays, SHAGN triangles, Table 1 OEIS checks, submultinomial correspondence ($2 \le m \le \lfloor N/2 \rfloor + 1$) | `Papers/arxiv_2609_08523/TriangularArrays.lean` | `ascPochhammer_add_eval`, `finrank_homogeneousSubmodule_eq_ascPochhammer_div_factorial`, `hagn`, `sum_hagn_eq_one`, `hagn_odd`, `shagn_odd`, `shagn_N`, `transferMatrixEntry11_bivariate_shagn`, `table1_row_n1`, `table1_sample_entries`, `submultinomialPoly`, `transferMatrixEntry11_submultinomial` |
| Appendices A–B (Eqs. 21–24, 27, 814, 829) | Clifford algebra $\mathcal{C}\ell_{0,m}$, paravectors $\mathcal{A}_m$ (`CliffordAlgebra.paravector`, `star`), $\mathcal{C}\ell_{0,1} \cong \mathbb{C}$, hypercomplex Appell polynomials $P_k^m(x,\bar{x})$, three Appell properties (left monogenicity `leftCauchyRiemann` / `IsLeftMonogenicOn` and conjugate Cauchy–Riemann `conjLeftCauchyRiemann`), real-axis and complex restrictions | `Papers/arxiv_2609_08523/CliffordAppell.lean` | `cliffordGen_sq`, `cliffordGen_anticomm`, `paravectorSubspace`, `paravector_mem_paravectorSubspace`, `paravector_commute_star`, `paravector_mul_star_eq_norm_sq`, `cliffordZeroOneAlgEquivComplex`, `hypercomplexAppellPoly`, `hypercomplexAppellPoly_zero`, `hypercomplexAppellPoly_homog`, `leftCauchyRiemann_hypercomplexAppellPoly`, `isLeftMonogenicOn_hypercomplexAppellPoly`, `conjLeftCauchyRiemann_hypercomplexAppellPoly`, `hypercomplexAppellPoly_real_axis`, `hypercomplexAppellPoly_complex` |
| Appendix A (Eqs. 25–26, Prop. 4, Rem. 1) | Inverse of $1 - z$ in $\mathcal{C}\ell_{0,m}$ for $\|x\| < 1$, generalized Cauchy-kernel generating function $(1 - z)^{-1} \|e_0 - x\|^{1 - m} = \sum_{k=0}^\infty ((m)_k / k!) P_k^m(z, \bar{z})$ in $\mathcal{C}\ell_{0,m}$, classical complex generalized geometric series | `Papers/arxiv_2609_08523/CauchyKernelSeries.lean` | `ringInverse_one_sub_paravector`, `hasSum_hypercomplexAppellPoly`, `hasSum_hypercomplexAppellPoly_cauchyKernel`, `hasSum_complex_geom_series` |
