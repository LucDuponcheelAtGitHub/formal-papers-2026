# Simultaneous Diagonalization via Congruence: Nondegenerate Families of Symmetric Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Leandro G. Gomes, *Simultaneous diagonalization via congruence: Nondegenerate families of symmetric matrices* (`arXiv:2610.37355v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Simultaneous diagonalization via congruence: Nondegenerate families of symmetric matrices*
- **Author(s)**: Leandro G. Gomes
- **Copyright**: Copyright © 2026 Leandro G. Gomes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37355 (`arXiv:2610.37355v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, intermediate propositions, eigenspace decomposition lemmas, main theorems, and corollaries in the compiled text of `Diagonalization.tex` (`arXiv:2610.37355v1`, lines 1–321 through `\end{document}`):

- **Coordinate-free theory (Section 2, )**:
  - For a family $\{\gamma_t\}_{t \in \mathcal{I}}$ of symmetric bilinear forms on a finite-dimensional real vector space $E$ with a nondegenerate member $\gamma_{t_0}$, the associated linear operator $G_{t_0}(t) = \gamma_{t_0}^{\#} \circ \gamma_t^{\flat}$ (`assocOperator`) and bilinear form $b_{t_0}(s, t)(u, v) = \gamma_s(u, G_{t_0}(t) v)$ (`assocBilin`).
  - Pair simultaneous diagonalizability criterion (, `simulDiagonalizable_pair_iff_isDiagonalizableOp`) and symmetry criterion $b_{t_0}(s, t) \text{ symmetric} \iff b_{t_0}(s, t) = b_{t_0}(t, s)$ (, `isSymm_assocBilin_iff_comm`).
  - Eigenspace $\gamma_s$-orthogonality (, `apply_eq_zero_of_mem_eigenspace_ne`), eigenspace membership via $\gamma_{t_0}$-orthogonality (, `mem_eigenspace_iff_forall_ne_orthogonal`), invariance of eigenspaces under $G_{t_0}(s)$ (`assocOperator_mem_eigenspace`), and inductive simultaneous diagonalization (, `simulDiagonalizableForm_iff`).
  - Nondegeneracy and self-adjointness of $G_{t_0}(t)$ when $\gamma_{t_0}$ is positive or negative definite, yielding the definite-member corollary (, `simulDiagonalizableForm_iff_of_isDefinite`).
- **Matrix formulations (Section 1 & Section 2)**:
  - Basis-matrix representations $[G_{t_0}(t)]_{\mathfrak{B}} = [\gamma_{t_0}]_{\mathfrak{B}}^{-1} [\gamma_t]_{\mathfrak{B}}$ (`toMatrix_assocOperator_eq_inv_mul`) and $[b_{t_0}(s, t)]_{\mathfrak{B}} = [\gamma_s]_{\mathfrak{B}} [\gamma_{t_0}]_{\mathfrak{B}}^{-1} [\gamma_t]_{\mathfrak{B}}$ (`toMatrix_assocBilin_eq_mul_inv_mul`), plus transpose symmetry $b_{ij}^{\mathsf{T}} = b_{ji}$ (`matrixAssocBilin_transpose`).
  - Matrix simultaneous diagonalization via congruence $Q^{\mathsf{T}} A_i Q$ relative to an invertible linear combination $A_0$ (, `simulCongruentDiag_iff_of_linearComb` and `simulCongruentDiag_fin_iff`) and its positive/negative definite specialization (, `simulCongruentDiag_iff_of_isDefinite_linearComb` and `simulCongruentDiag_fin_iff_of_isDefinite`).

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_37355.lean` | Public module exporting all formalization components. |
| `Papers/arxiv_2610_37355/Defs.lean` | Operator/matrix diagonalizability, simultaneous diagonalizability of bilinear forms and matrices via congruence, definiteness predicates, `assocOperator`, and `assocBilin`. |
| `Papers/arxiv_2610_37355/PairAndSymmetry.lean` | Proposition 1 (`\ref{Prop:DiagonalizacaoG}`), Proposition 2 (`\ref{Prop:SimetriaB}`), eigenspace orthogonality and membership characterizations, and $G_{t_0}(s)$-invariance of eigenspaces. |
| `Papers/arxiv_2610_37355/MainTheorem.lean` | Theorem 2 (`\ref{Thm:SimultaneousDiagonalization}`) proved by strong induction on $\dim_{\mathbb{R}} E$, definiteness lemmas, and Corollary 2 (`\ref{Cor:SimultaneousDiagonalization}`). |
| `Papers/arxiv_2610_37355/MatrixForm.lean` | Basis-matrix formulas, matrix-form equivalences, Theorem 1 (`\ref{Th:SimultaneousDiagonalizationMatrix}`), and Corollary 1 (`\ref{Cor:SimultaneousDiagonalizationMatrixDefinite}`). |
| `Papers/arxiv_2610_37355/Witnesses.lean` | Concrete $2 \times 2$ real symmetric matrix witnesses establishing joint satisfiability on indefinite non-commuting pairs and necessity of conditions (SD1) and (SD2). |
