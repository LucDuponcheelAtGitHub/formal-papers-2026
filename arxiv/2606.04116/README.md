# Carbery's Inequality in the Schatten--von Neumann Classes (`arXiv:2606.04116`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Carbery's inequality in the Schatten--von Neumann classes*
- **Author(s)**: Ziang Chen, Paata Ivanisvili, Jose Madrid, Haozhu Wang
- **Copyright**: Copyright © 2026 Ziang Chen, Paata Ivanisvili, Jose Madrid, Haozhu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04116v1 (`arXiv:2606.04116v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes the complete mathematical content of `arXiv:2606.04116` unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for arbitrary complex Hilbert spaces $\mathcal{H}$ (not restricted to separable spaces).

Given $p \ge 2$ with conjugate exponent $p' = p / (p - 1)$, a family $(T_j)$ of operators in the Schatten--von Neumann class $S_p(\mathcal{H})$, and a symmetric matrix $(\alpha_{ij})$ with entries in $[0, 1]$ satisfying
$$
\|T_i T_j^*\|_{S_{p/2}} \le \alpha_{ij}^2 \|T_i\|_{S_p}\|T_j\|_{S_p}
\quad\text{and}\quad
\|T_i^* T_j\|_{S_{p/2}} \le \alpha_{ij}^2 \|T_i\|_{S_p}\|T_j\|_{S_p},
$$
we prove Carbery's sharpened triangle inequality:
$$
\Bigl\|\sum_{j} T_j\Bigr\|_{S_p}
\le \bigl\|(\alpha_{ij}^{p'})\bigr\|_{\ell_2 \to \ell_2}^{1/p'}
\Bigl(\sum_{j} \|T_j\|_{S_p}^p\Bigr)^{1/p}.
$$

We also formalize the Schur-norm comparison corollary, the sharpness/optimality of the exponent $p'$ for every $p \ge 2$, the countable-family extension in $S_p(\mathcal{H})$, and the endpoint $p = \infty$ inequality in bounded operator norm.

## Section-to-Module Mapping

| Source Location (`SchatennG.tex`) | Mathematical Content | Lean Module (`Papers.arxiv_2606_04116.*`) |
|:--- |:--- |:--- |
| Section 1, eq. (1) | Carbery almost-orthogonality conditions in $S_p(\mathcal{H})$ and $B(\mathcal{H})$ | `Defs` (`IsCarberyOrthogonal`, `IsCarberyOrthogonalOpNorm`) |
| Section 1, Theorem 1.1 | Main sharpened triangle inequality in $S_p(\mathcal{H})$ for all $p \ge 2$ | `MainTheorem` (`carbery_schatten_fin_sum_le`, `carbery_schatten_sum_le`) |
| Section 1, Remark 1.2 | Comparison chain $\lVert(\alpha_{ij}^{p'})\rVert_2 \le \lVert(\alpha_{ij}^{p'})\rVert_1 \le \lVert(\alpha_{ij})\rVert_1$ and Schur corollary | `Defs` (`l2_opNorm_alphaPowMatrix_le_maxColL1Norm`), `MainTheorem` (`carbery_schatten_fin_sum_le_schur`) |
| Section 1, Remark 1.3 | Optimality of the exponent $p'$ for every $p \ge 2$ | `MainTheorem` (`exists_carbery_exponent_counterexample`) |
| Section 2 | Block row operator $R$ and Gram operator $X = R^* R$ on $\mathcal{H}^N$ | `Defs` (`blockRowOp`, `blockGramOp`, `gauge_schatten_blockGramOp_eq`, `opNorm_blockGramOp_eq`) |
| Subsection 2.1 | Positive case $p = 2$ via Hilbert--Schmidt inner product | `Defs` (`hilbertSchmidt_cfc_sqrt_comp_sq_le_traceClass`, `carbery_schatten_two_of_isPositive`) |
| Subsection 2.2, part 1 | Weyl majorant bound and complex interpolation $F(z)$ for finite-rank positive operators ($p > 2$) | `FiniteRankPositive` (`tsum_singularValue_rpow_cfc_sqrt_comp_le`, `carbery_schatten_of_isPositive_of_hasFiniteRange`) |
| Subsection 2.2, part 2 | Finite-rank positive approximation and general positive case ($p \ge 2$) | `PositiveApprox` (`exists_isPositive_finiteRank_norm_sub_lt`, `carbery_schatten_of_isPositive`) |
| Subsection 2.3, Lemma 2.1 | $2 \times 2$ positive dilation $P_j$, off-diagonal bound $2\lVert B\rVert_{S_p} \le \lVert M\rVert_{S_p}$, and reduction to positive case | `PositiveDilation` (`positiveDilation`, `offDiag_schatten_le`, `isCarberyOrthogonal_positiveDilation`), `MainTheorem` |
| Section 2.4.1 | Extension to countable sequences $(T_j)_{j \ge 0} \subset S_p(\mathcal{H})$ | `MainTheorem` (`RepresentsL2Matrix`, `summable_of_isCarberyOrthogonal_nat`, `carbery_schatten_tsum_le`) |
| Section 2.4.2, Remark 1.4 | Endpoint $p = \infty$ operator-norm inequality for positive and general operators | `PositiveDilation` (`offDiag_opNorm_le`, `carbery_opNorm_sum_le_of_isPositive`, `carbery_opNorm_sum_le`, `carbery_opNorm_fin_sum_le`) |
