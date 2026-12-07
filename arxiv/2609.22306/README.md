# On the Unified Generalized $q$-Stirling Matrices and Their Matrix Decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amerah M. Dibagulun, Charles B. Montero, and Mahid M. Mangontarum,
*On the Unified Generalized $q$-Stirling Matrices and Their Matrix Decompositions* (`arXiv:2609.22306v1`).

## Formalization Notes

Formalization notes for `On_the_Unified_Generalized__q_-Stirling_Matrices_and_Their_Matrix_Decompositions.tex` (`arXiv:2609.22306v1`).

All main results of the paper (Theorem 2.1, Definition 2.2, Theorem 2.3, Corollaries 2.4–2.6, and Theorem 3.1) hold verbatim as stated in Sections 2 and 3 (under the standing $q$-calculus hypotheses $0 < q$ and $q \neq 1$). Two minor typographical discrepancies appear in the Section 1 background review quoting Corcino, Hsu, and Tan (2006):

1. **Sign of $[\gamma]_q$ in the quoted triangular recurrence (Section 1, Equation `\eqref{recqgenstir}`, line 217)**:
   - **Source text (`arXiv:2609.22306v1`, line 217)**:
     $$\sigma^1[n+1, k] = \sigma^1[n, k-1] + ([k\beta]_q - [n\alpha]_q - [\gamma]_q)\sigma^1[n, k].$$
   - **Note**: Expanding $\langle [t]_q \mid [\alpha]_q \rangle_{n+1} = ([t]_q - [n\alpha]_q)\langle [t]_q \mid [\alpha]_q \rangle_n$ via $[t]_q - [n\alpha]_q = ([t]_q - [\gamma]_q - [k\beta]_q) + ([k\beta]_q - [n\alpha]_q + [\gamma]_q)$ gives $+[\gamma]_q$ rather than $-[\gamma]_q$ (matching the $q \to 1$ limit $+(k\beta - n\alpha + \gamma)$ written on line 225). For $q = 2, \alpha = \beta = \gamma = 1, n = 1, k = 1$, the horizontal generating function `\eqref{result1}` yields $\sigma^1[2, 1; 1, 1, 1]_2 = 2$, whereas the quoted recurrence with $-[\gamma]_q$ gives $1 + (1 - 1 - 1)\cdot 1 = 0$.
   - **Formalization note**: Verified in `Papers.arxiv_2609_22306.errata_corcino_recurrence_counterexample` (`Papers/arxiv_2609_22306/Decompositions.lean`). None of the paper's numbered theorems or corollaries rely on Equation `\eqref{recqgenstir}`.

2. **Lower index of the prefactor product in the quoted explicit formula (Section 1, line 221)**:
   - **Source text (`arXiv:2609.22306v1`, line 221)**:
     $$\sigma^1[n, k] = \left(\prod_{i=0}^k [\beta i]_q\right)^{-1} \sum_{j=0}^k (-1)^{k-j} q^{\beta\left[\binom{j+1}{2} - kj\right]} \begin{bmatrix} k \\ j \end{bmatrix}_{q^\beta} \prod_{j=0}^{n-1} ([\beta j]_q + [\gamma]_q - [\alpha i]_q).$$
   - **Note**: Starting the prefactor product at $i = 0$ includes the factor $[\beta \cdot 0]_q = [0]_q = 0$, making $\prod_{i=0}^k [\beta i]_q = 0$ (the product runs over $i = 1, \dots, k$, corresponding to the $q \to 1$ prefactor $\frac{1}{k!\beta^k}$ on line 228).
   - **Formalization note**: Verified in `Papers.arxiv_2609_22306.errata_corcino_explicit_zero_factor` (`Papers/arxiv_2609_22306/Decompositions.lean`). None of the paper's numbered theorems or corollaries rely on this introductory display.

## Source & Attribution

- **Title**: *On the Unified Generalized $q$-Stirling Matrices and Their Matrix Decompositions*
- **Author(s)**: Amerah M. Dibagulun, Charles B. Montero, Mahid M. Mangontarum
- **Copyright**: Copyright © 2026 Amerah M. Dibagulun, Charles B. Montero, Mahid M. Mangontarum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22306 (`arXiv:2609.22306v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, and corollaries in Sections 2 and 3 of the compiled preprint (`On_the_Unified_Generalized__q_-Stirling_Matrices_and_Their_Matrix_Decompositions.tex`, `arXiv:2609.22306v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for all real parameters $\alpha, \beta, \gamma \in \mathbb{R}$ and real $q$ satisfying the standing $q$-calculus regularity conditions $0 < q$ and $q \neq 1$:

- **Real-parameter $q$-bracket and generalized $q$-factorials**: $[x]_q = (q^x - 1)/(q - 1)$, the generalized $q$-factorial $\langle u \mid [\alpha]_q \rangle_n = \prod_{j=0}^{n-1} (u - [\alpha j]_q)$, and the infinite column vector $\mathbf{v}_\alpha(u) : \mathbb{N} \to \mathbb{R}$.
- **Exponential-type Stirling numbers, unified generalized $q$-Stirling matrices, and translated $q$-Whitney numbers**: constructive polynomial-basis coordinate extraction (`polyBasisCoeff`) defines $S[n, k; a, b, c]$, $\sigma^1[n, k; \alpha, \beta, \gamma]_q$, $\sigma^2[n, k; \alpha, \beta, \gamma]_q$, the infinite lower-triangular matrices $\sigma^1_{\alpha,\beta,\gamma}, \sigma^2_{\alpha,\beta,\gamma} : \mathrm{Matrix}\; \mathbb{N}\; \mathbb{N}\; \mathbb{R}$, and the translated $q$-Whitney numbers $w^1_{(\alpha)}[n, k]_q$ and $w^2_{(\alpha)}[n, k]_q$.
- **Horizontal generating functions and matrix-vector relations** (Theorem 2.1, Definition 2.2, Theorem 2.3): polynomial and scalar horizontal generating functions together with $\mathbf{v}_\alpha([t]_q) = \sigma^1_{\alpha,\beta,\gamma} \mathbf{v}_\beta([t]_q - [\gamma]_q)$ and $\mathbf{v}_\beta([t]_q) = \sigma^2_{\alpha,\beta,\gamma} \mathbf{v}_\alpha([t]_q + [\gamma]_q)$.
- **Parameter specializations** (Corollaries 2.4–2.6): closed-form entries of $\sigma^i_{\alpha,0,0}$, $\sigma^i_{0,\beta,0}$, and $\sigma^i_{0,0,\gamma}$ ($i \in \{1, 2\}$) in terms of translated $q$-Whitney numbers and binomial coefficients.
- **Matrix decompositions** (Theorem 3.1): three-factor lower-triangular matrix factorizations $\sigma^1_{\alpha,\beta,\gamma} = \sigma^1_{\alpha,0,0} \sigma^1_{0,0,\gamma} \sigma^1_{0,\beta,0}$ and $\sigma^2_{\alpha,\beta,\gamma} = \sigma^2_{0,\beta,0} \sigma^2_{0,0,\gamma} \sigma^2_{\alpha,0,0}$, together with the resulting non-recursive double-sum formulas for their entries.

## Module Structure & Source Correspondence

- `Papers/arxiv_2609_22306.lean`: root export module importing `Defs`, `MatrixRelations`, and `Decompositions`.
- `Papers/arxiv_2609_22306/Defs.lean`: definitions and specification lemmas for `qBracket`, `genQFactorial`, `genQFactorialPoly`, `genQFactorialVec`, `polyBasisCoeff`, `expStirling`, `sigmaOne`, `sigmaTwo`, `sigmaOneMatrix`, `sigmaTwoMatrix` (Definition 2.2), `transQWhitneyFirst`, and `transQWhitneySecond`.
- `Papers/arxiv_2609_22306/MatrixRelations.lean`:
  - Theorem 2.1 (`\label{thm1}`, `\eqref{result1}`, `\eqref{result2}`): `sigmaOne_horizontal_gf`, `sigmaTwo_horizontal_gf`, `genQFactorialPoly_eq_sum_sigmaOne`, `genQFactorialPoly_eq_sum_sigmaTwo`.
  - Definition 2.2: `sigmaOneMatrix_isLowerTriangular`, `sigmaTwoMatrix_isLowerTriangular`.
  - Theorem 2.3 (`\label{thm2}`, `\eqref{result3}`, `\eqref{result4}`): `genQFactorialVec_eq_sigmaOneMatrix_ltMulVec`, `genQFactorialVec_eq_sigmaTwoMatrix_ltMulVec`.
  - Corollary 2.4 (`\label{thm3}`, `\eqref{result5}`, `\eqref{result6}`): `sigmaOne_alpha_zero_zero`, `sigmaTwo_alpha_zero_zero`.
  - Corollary 2.5 (`\label{thm4}`, `\eqref{result7}`, `\eqref{result8}`): `sigmaOne_zero_beta_zero`, `sigmaTwo_zero_beta_zero`.
  - Corollary 2.6 (`\label{thm5}`, `\eqref{result9}`, `\eqref{result10}`): `sigmaOne_zero_zero_gamma`, `sigmaTwo_zero_zero_gamma`.
- `Papers/arxiv_2609_22306/Decompositions.lean`:
  - Polynomial-basis uniqueness for lower-triangular matrices (Section 3): `eq_of_isLowerTriangular_of_ltMulVec_polyBasis_eq`.
  - Theorem 3.1 (`\label{thm6}`, `\eqref{finalresult1}`, `\eqref{finalresult2}`): `sigmaOneMatrix_decomposition`, `sigmaOneMatrix_decomposition_assoc`, `sigmaTwoMatrix_decomposition`, `sigmaTwoMatrix_decomposition_assoc`.
  - Non-recursive entrywise expansions and witnesses: `sigmaOne_eq_sum_decomposition`, `sigmaTwo_eq_sum_decomposition`, `sigmaOne_self`, `sigmaTwo_self`, `nondegenerate_witness_qTwo`.

See `## Formalization Notes` for formalization notes on two introductory background formulas quoted from Corcino et al. (2006).
