# The Double Splitting Iteration Method for Solving the Large Indefinite Least Squares Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Li and Lingsheng Meng, *"The double splitting iteration method for solving the large indefinite least squares problem"* (`arXiv:2605.05551v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on minor statement conventions and typographical details in Jun Li and Lingsheng Meng, *"The double splitting iteration method for solving the large indefinite least squares problem"* (`DS_Iteration.tex`, `arXiv:2605.05551v1`):

1. **Explicit positive definiteness of the normal matrix $A^T J A$** (`DS_Iteration.tex`, Section 1, lines 66 and 81; Section 2, lines 180 and 212):
   - In Section 1, the authors assume $A_1 \in \mathbb{R}^{p \times n}$ has full column rank (so $A_1^T A_1$ is symmetric positive definite) and note that uniqueness of the ILS solution holds when $A^T J A = A_1^T A_1 - A_2^T A_2$ is symmetric positive definite. In Section 2, the proof of Theorem 2.1 explicitly invokes $A^T J A \succ 0$ both to exclude $\lambda = 1$ (since $(P - R - S)\ell_1 = A^T J A \ell_1 = 0$ implies $\ell_1 = 0$) and to obtain $a_2 < a_1$ (since $a_1 - a_2 = \ell_2^* A^T J A \ell_2 / \ell_2^* \ell_2 > 0$).
   - Because full column rank of $A_1$ alone only implies $A_1^T A_1 \succ 0$ and not $A_1^T A_1 - A_2^T A_2 \succ 0$, the formalization states `((ilsMatrix A₁ A₂)ᵀ * ilsSignature * ilsMatrix A₁ A₂).PosDef` explicitly in `tendsto_dsIterate_atTop` and related theorems, and proves in `posDef_transpose_mul_of_posDef_normal` that $(A^T J A) \succ 0$ automatically implies $(A_1^T A_1) \succ 0$.

2. **Caption numbering in Section 3** (`DS_Iteration.tex`, Section 3, lines 261, 277, 325, 334):
   - The numerical experiments section is Section 3 (`\section{Numerical experiments}`), and the text on line 300 cites `Example 3.1`, whereas the captions of Figure 1, Table 1, Figure 2, and Table 2 refer to `Example 4.1` and `Example 4.2`. The formalization indexes the total least squares example as Example 3.2 matching the section numbering.

## Source & Attribution

- **Title**: *The double splitting iteration method for solving the large indefinite least squares problem*
- **Author(s)**: Jun Li, Lingsheng Meng
- **Copyright**: Copyright © 2026 Jun Li, Lingsheng Meng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.05551 (`arXiv:2605.05551v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, algebraic identities, spectral bounds, and convergence proofs in Sections 1–3 of `DS_Iteration.tex` (`arXiv:2605.05551v1`) are formalized and proved unconditionally under standard Lean axioms:

- **Indefinite least squares (ILS) formulation and normal equations** (Equations (1.1)–(1.2)): partitioned block representation $A = [A_1; A_2]$, $b = [b_1; b_2]$, signature matrix $J = \mathrm{diag}(I_p, -I_q)$, normal matrix decomposition $A^T J A = A_1^T A_1 - A_2^T A_2$, quadratic expansion of $(b - A x)^T J (b - A x)$ around a normal-equation solution, and global minimizer characterization when $A^T J A \succ 0$.
- **Double splitting (DS) scheme and augmented block system** (Equations (2.1)–(2.4), Remark 2.1, Algorithm 2.1): splitting matrices $P = \alpha I + A_1^T A_1$, $R = A_2^T A_2$, $S = \alpha I$, two-step iteration $x^{k+1} = P^{-1} R x^k + P^{-1} S x^{k-1} + P^{-1} A^T J b$, equivalence with the $2n \times 2n$ block iteration matrix $W$, error propagation via powers $W^k$, and positive definiteness of $P + S$ and $A^T J A + 2 R$.
- **Young's quadratic root modulus lemma** (Lemma 2.1): necessary and sufficient conditions $|q| < 1$ and $|p| < 1 + q$ for all complex roots of $z^2 - p z + q = 0$ to satisfy $|z| < 1$.
- **Spectral radius bound and unconditional convergence** (Equations (2.5)–(2.7), Theorem 2.1): exclusion of $\mu = 1$, Rayleigh-quotient quadratic reduction, bound $\rho(W) < 1$ for every $\alpha > 0$, convergence $W^k \to 0$, and global convergence of $\{x^k\}$ to the unique normal-equation solution and global ILS minimizer for arbitrary initial guesses $x^0, x^1 \in \mathbb{R}^n$.
- **Total least squares (TLS) specialization and intended-domain witness** (Section 3, Example 3.2): reduction of $(B^T B - \sigma^2 I) x = B^T d$ to the partitioned ILS problem $[B; \sigma I] x \approx [d; 0]$ and a concrete non-degenerate $3 \times 2$ indefinite witness.

Empirical MATLAB runtime and iteration-count benchmarks reported in Section 3 (Figures 1–2 and Tables 1–2) are outside the scope of formal proof.

## Module Structure

- `Papers/arxiv_2605_05551.lean`: root export module importing `Defs` and `Convergence`.
- `Papers/arxiv_2605_05551/Defs.lean`: ILS problem definitions, normal equation variational optimality, double splitting matrices $(P, R, S)$, two-step iteration, augmented block operator $W$, error propagation, and Remark 2.1 identities.
- `Papers/arxiv_2605_05551/Convergence.lean`: Young's quadratic root modulus theorem (Lemma 2.1), spectral radius bound $\rho(W) < 1$, unconditional convergence (Theorem 2.1), TLS reduction (Example 3.2), and non-degenerate witness.

## Statement Index

| Source Item (`DS_Iteration.tex`, `arXiv:2605.05551v1`) | Lean Declaration (`Papers.arxiv_2605_05551`) |
|:--- |:--- |
| ILS problem & normal equation, eqs. (1.1)–(1.2) | `ilsObjective`, `isLeast_ilsObjective_of_normalEq`, `ilsObjective_eq_min_iff` |
| Double splitting $A^T J A = P - R - S$, eqs. (2.1)–(2.2) | `dsP`, `dsR`, `dsS`, `dsP_sub_dsR_sub_dsS` |
| Two-step DS iteration & augmented form, eqs. (2.3)–(2.4), Alg. 2.1 | `dsStep`, `dsIterate`, `dsIterMatrix`, `augVec_dsIterate_succ_eq`, `augVec_dsIterate_sub_eq_pow_mulVec` |
| Remark 2.1 SPD criteria ($P + S \succ 0$, $A^T J A + 2 R \succ 0$) | `posDef_dsP_add_dsS`, `posDef_normalMatrix_add_two_smul_dsR` |
| Lemma 2.1 (`\label{lem2.1}`, Young 1971) | `young_quadratic_roots_norm_lt_one_iff` |
| Eigenvalue system & Rayleigh quadratic, eqs. (2.5)–(2.7) | `dsIterMatrix_mulVec_eq_smul_iff`, `dsIterMatrix_eigenvalue_ne_one_and_lower_ne_zero`, `dsIterMatrix_eigenvalue_quadratic` |
| Theorem 2.1 | `spectralRadius_dsIterMatrix_lt_one`, `tendsto_dsIterate_atTop`, `tendsto_dsIterate_isLeast_ilsObjective` |
| Example 3.2 (TLS-to-ILS equivalence) | `tls_normalMatrix_and_rhs_eq`, `tendsto_dsIterate_tls` |
