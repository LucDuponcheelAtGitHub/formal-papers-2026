# Formalization of "On the Positivity of a Class of Cauchy-Like Matrices" (`arXiv:2606.11100v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Augusto Ferrante's paper
*On the Positivity of a Class of Cauchy-Like Matrices* (`arXiv:2606.11100v1`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: On the Positivity of a Class of Cauchy-Like Matrices
- **Author**: Augusto Ferrante
- **Copyright**: Copyright © 2026 Augusto Ferrante (retained under the Creative Commons Attribution
  4.0 International license)
- **Source**: [https://arxiv.org/abs/2606.11100](https://arxiv.org/abs/2606.11100) (`arXiv:2606.11100v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of the CC BY
  4.0 license (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_11100/`, the
  umbrella module `Papers/arxiv_2606_11100.lean`, and the accompanying documentation (`README.md`)
  are an AI-generated Lean 4 formalization adapted from the source preprint. No endorsement by or
  affiliation with the original author or licensor is implied.

## Overview

All definitions, lemmas, propositions, and the main theorem of `arXiv:2606.11100v1` are
formalized over Lean's real numbers `ℝ` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), without custom axioms, megatheorems, or open-conjecture
hypotheses.

Given positive pairwise distinct nodes $\lambda_1, \dots, \lambda_n > 0$ (and in particular
$0 < \lambda_1 < \lambda_2 < \dots < \lambda_n$) and $1 \le k, l \le n$, define the
elementary-symmetric ratio weights
$$
r_i(k, l) = \frac{\sigma_{n-k}^{(i)}(\lambda)}{\sigma_{n-l}^{(i)}(\lambda)},
\qquad
C_{ij} = \frac{r_i(k, l) + r_j(k, l)}{\lambda_i + \lambda_j}.
$$
The formalization proceeds along the exact architecture of the paper:

1. Passing to reciprocal variables $x_i = 1 / \lambda_i$ yields a symmetric diagonal congruence
   $C = X D_{l-1}^{-1} A_n^{(k-1,l-1)}(x) D_{l-1}^{-1} X$, reducing $C \succeq 0$ to
   $A_n^{(p,q)}(x) \succeq 0$ for $0 \le p, q \le n - 1$ (and in fact all $p, q \in \mathbb{N}$).
2. Using Cauchy matrix positive definiteness (`Papers.arxiv_2606_11100.cauchy_posDef`) and
   rational-function uniqueness at reflected points (Lemma 2.1), polynomial generating-function
   identities establish $u_r^\top z = \alpha_r e_r(x)$, $B_n^{(r)}(x) z = \alpha_r u_r$, and
   $K U_r w = \beta_r u_r$ (Proposition 3.1), which settle the $l = n$ case
   (`Papers.arxiv_2606_11100.cauchyLikeAuxB_posSemidef`).
3. A bijective monomial-pairing proof expands the alternating sum $s_{p,q}(x)$ into manifestly
   nonnegative square-weighted monomials (Lemma 3.1) and gives the analogous explicit positive
   expansion for the principal-submatrix remainder $R_{p,q}(x_I, x_J)$.
4. Bivariate polynomial generating functions show that the augmented matrix
   $\mathcal{H}_n^{(p,q)}(x)$ annihilates $[-\gamma_{p,q}; w] \ne 0$, whence
   $\det \mathcal{H}_n^{(p,q)}(x) = 0$ (Lemma 3.2).
5. Strong induction on $n$ via the principal-minor criterion, remainder positivity, and the
   corank-one adjugate factorization yields $\mathcal{H}_n^{(p,q)}(x) \succeq 0$
   (Proposition 3.2), hence $A_n^{(p,q)}(x) \succeq 0$ and $C \succeq 0$ (Theorem 1.1).

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Section 2 (Cauchy positive definiteness, Lemma 2.1, & reciprocal reformulation), Section 3.1 congruence | `Papers.arxiv_2606_11100.Preliminaries` | `Papers.arxiv_2606_11100.esymmNodes`, `Papers.arxiv_2606_11100.esymmNodesExcept`, `Papers.arxiv_2606_11100.cauchyLikeWeight`, `Papers.arxiv_2606_11100.cauchyLike`, `Papers.arxiv_2606_11100.cauchyLikeAuxA`, `Papers.arxiv_2606_11100.cauchyLikeAuxB`, `Papers.arxiv_2606_11100.cauchy`, `Papers.arxiv_2606_11100.cauchy_posDef`, `Papers.arxiv_2606_11100.IsStrictlyProper`, `Papers.arxiv_2606_11100.eq_of_isStrictlyProper_of_denom_dvd_of_eval_eq`, `Papers.arxiv_2606_11100.recipNodes`, `Papers.arxiv_2606_11100.esymmNodesExcept_inv`, `Papers.arxiv_2606_11100.cauchyLikeWeight_eq_div`, `Papers.arxiv_2606_11100.cauchyLike_eq_congruence`, `Papers.arxiv_2606_11100.cauchyLike_posSemidef_iff`, `Papers.arxiv_2606_11100.cauchyLikeAuxA_last_eq_congruence` |
| Section 3.2 (Lemma 3.1) & Section 3.4 remainder | `Papers.arxiv_2606_11100.ScalarPositivity` | `Papers.arxiv_2606_11100.esymmOn`, `Papers.arxiv_2606_11100.esymmOnExcept`, `Papers.arxiv_2606_11100.scalarSymmOn`, `Papers.arxiv_2606_11100.scalarSymm`, `Papers.arxiv_2606_11100.scalarSymm_eq_positive_expansion`, `Papers.arxiv_2606_11100.scalarSymm_nonneg`, `Papers.arxiv_2606_11100.esymmNodes_eq_sum_compl`, `Papers.arxiv_2606_11100.esymmNodesExcept_eq_sum_compl`, `Papers.arxiv_2606_11100.remainderSymm`, `Papers.arxiv_2606_11100.remainderSymm_eq_explicit`, `Papers.arxiv_2606_11100.remainderSymm_nonneg` |
| Section 3.1 (Proposition 3.1) | `Papers.arxiv_2606_11100.CauchyIdentities` | `Papers.arxiv_2606_11100.cauchyLikeVec`, `Papers.arxiv_2606_11100.cauchyLikeDiag`, `Papers.arxiv_2606_11100.cauchyLikeAuxB_eq_mul_add_mul`, `Papers.arxiv_2606_11100.cauchyLikeHVec`, `Papers.arxiv_2606_11100.cauchyLikeZVec`, `Papers.arxiv_2606_11100.cauchyLikeWVec`, `Papers.arxiv_2606_11100.cauchyLikeWVec_ne_zero`, `Papers.arxiv_2606_11100.cauchyLikeAlpha`, `Papers.arxiv_2606_11100.cauchyLikeBeta`, `Papers.arxiv_2606_11100.cauchyLikeVec_dotProduct_zVec`, `Papers.arxiv_2606_11100.cauchyLikeAuxB_mulVec_zVec`, `Papers.arxiv_2606_11100.cauchy_mulVec_diag_mulVec_wVec` |
| Sections 3.3–3.4 (Lemma 3.2 & Proposition 3.2) | `Papers.arxiv_2606_11100.AugmentedMatrix` | `Papers.arxiv_2606_11100.cauchyLikeHadamardVec`, `Papers.arxiv_2606_11100.cauchyLikeGamma`, `Papers.arxiv_2606_11100.cauchyLikeAugMatrix`, `Papers.arxiv_2606_11100.cauchyLikeAugKernelVec`, `Papers.arxiv_2606_11100.cauchyLikeAuxA_eq_mul_add_mul`, `Papers.arxiv_2606_11100.cauchyLikeAuxA_mulVec_wVec`, `Papers.arxiv_2606_11100.cauchyLikeHadamardVec_dotProduct_wVec`, `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_mulVec_kernelVec`, `Papers.arxiv_2606_11100.det_cauchyLikeAugMatrix_eq_zero`, `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_posSemidef`, `Papers.arxiv_2606_11100.cauchyLikeAuxA_posSemidef` |
| Section 1 (Theorem 1.1), Section 3.1 ($B_n^{(r)} \succeq 0$), witnesses | `Papers.arxiv_2606_11100.MainTheorem` | `Papers.arxiv_2606_11100.cauchyLikeAuxB_posSemidef`, `Papers.arxiv_2606_11100.cauchyLike_posSemidef`, `Papers.arxiv_2606_11100.cauchyLike_posSemidef_of_strictMono`, `Papers.arxiv_2606_11100.cauchyLike_finThree_posSemidef`, `Papers.arxiv_2606_11100.exists_cauchyLike_posSemidef_not_posDef_finTwo`, `Papers.arxiv_2606_11100.exists_cauchyLike_not_posSemidef_finTwo` |
