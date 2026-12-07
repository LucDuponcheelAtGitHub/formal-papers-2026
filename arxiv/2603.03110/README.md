# Joint Distribution of Leftmost Digits in Positional Notation and Schanuel's Conjecture

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wayne M. Lawton, *Joint distribution of leftmost digits in positional notation and Schanuels's conjecture* (`arXiv:2603.03110v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with explicit conjecture hypotheses for the open transcendence conjectures in Sections 3–4.

## Source & Attribution

- **Title**: *Joint distribution of leftmost digits in positional notation and Schanuels's conjecture*
- **Author(s)**: Wayne M Lawton
- **Copyright**: Copyright © 2026 Wayne M Lawton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.03110 (`arXiv:2603.03110v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms):** `Complex.SchanuelConjecture` (`PaperLib.NumberTheory.Transcendental.ExponentialMatrix.Defs`), `Papers.arxiv_2603_03110.PrimeLogAlgIndepConjecture` (Conjecture 1), and `Papers.arxiv_2603_03110.InvLogLinearIndepConjecture` (Conjecture 2) enter as explicit `Prop` hypotheses in the conditional implications of Section 3 and the conditional multi-base surjectivity theorems of Section 4.

## Mathematical Scope

This formalization covers all compiled definitions, examples, lemmas, propositions, conjectures, and theorems of `arXiv:2603.03110v2` (`integers.tex`, Sections 1–4):

- **Unconditional results (under standard Lean axioms)**:
  - **Section 1**: The base-$b$ leftmost digit map $d_b : \mathbb{R}_+ \to \{1, \dots, b - 1\}$, the digit-lift sets $S(b, e, j) \subseteq \{1, \dots, b^e - 1\}$, and the base-power reduction $d_b(x) = j \iff d_{b^e}(x) \in S(b, e, j)$.
  - **Section 2**: Kronecker's density theorem for one-parameter subgroups $\varphi_\omega : \mathbb{R} \to \mathbb{T}^n$, the common-root characterization of $\mathbb{Q}$-linear dependence of $\ln b_1$ and $\ln b_2$, the exact image characterization of $B = (4, 8)$, and the complete unconditional equivalence $\mathrm{Surjective}(d_{(b_1, b_2)}) \iff \mathrm{LinearIndependent}\ \mathbb{Q}\ ![\ln b_1, \ln b_2]$ for distinct bases $b_1, b_2 \ge 3$ (with intended-domain witnesses $B = (3, 4)$, $B = (4, 8)$, and $B = (9, 3)$).
  - **Sections 3–4 (unconditional implications)**: The field-isomorphism characterization of Conjecture 1 ($\psi : \mathbb{Q}(z_1, \dots, z_m) \xrightarrow{\sim} \mathbb{Q}(\ln p_1, \dots, \ln p_m)$ with $\psi(z_j) = \ln p_j$); unique-prime-factorization proof that $\{\ln p : p \text{ prime}\}$ is $\mathbb{Q}$-linearly independent; the conditional chain $\mathrm{Complex.SchanuelConjecture} \implies \mathrm{PrimeLogAlgIndepConjecture} \implies \mathrm{InvLogLinearIndepConjecture}$; and the unconditional necessity of pairwise $\mathbb{Q}$-linear independence of $\{\ln b_1, \dots, \ln b_n\}$ for surjectivity of $d_B$ when $n \ge 2$ (with intended-domain witnesses $B = (3, 4, 5)$ and $B = (3, 4, 8)$).
- **Conditional results for $n \ge 3$ bases**:
  - Surjectivity of $d_B : \mathbb{R}_+ \to \prod_{i=1}^n \{1, \dots, b_i - 1\}$ when no pair in $\{\ln b_1, \dots, \ln b_n\}$ is $\mathbb{Q}$-linearly dependent is proved conditionally under explicit hypotheses `InvLogLinearIndepConjecture` (Conjecture 2), `PrimeLogAlgIndepConjecture` (Conjecture 1), or `Complex.SchanuelConjecture` (Schanuel's conjecture).

## Module Overview

All declarations live in `namespace Papers.arxiv_2603_03110` and are re-exported by [`Papers/arxiv_2603_03110.lean`](Papers/arxiv_2603_03110/):

| Module | Source Section / Labels | Main Declarations |
| :--- | :--- | :--- |
| [`PositionalNotation.lean`](Papers/arxiv_2603_03110/PositionalNotation.lean) | Section 1 (`\label{sec1}`, `\label{eq1}`–`\label{eq3}`) | `leftmostDigit`, `leftmostDigitHom`, `leftmostDigit_eq_iff_logb`, `leftmostDigit_eq_iff_unitAddCircle`, `digitLiftSet`, `leftmostDigit_eq_iff_mem_digitLiftSet` |
| [`TorusKronecker.lean`](Papers/arxiv_2603_03110/TorusKronecker.lean) | Section 2 | `torusLineHom`, `denseRange_torusLineHom_iff`, `denseRange_torusLineHom_comp_log` |
| [`TwoBaseJoint.lean`](Papers/arxiv_2603_03110/TwoBaseJoint.lean) | Section 2 (`\label{eq4}`–`\label{eq6}`) | `jointLeftmostDigitHom2`, `not_linearIndependent_log_pair_iff_exists_base_pow`, `jointLeftmostDigitHom2_eq_iff_mem_inter`, `example_four_eight_mem_range_iff`, `example_four_eight_excluded_pairs`, `mem_range_jointLeftmostDigitHom2_iff_exists_zpow`, `surjective_jointLeftmostDigitHom2_iff`, `surjective_jointLeftmostDigitHom2_three_four` |
| [`SchanuelMultiBase.lean`](Papers/arxiv_2603_03110/SchanuelMultiBase.lean) | Sections 3–4 | `PrimeLogAlgIndepConjecture`, `algebraicIndependent_log_iff_exists_ratFuncEquiv`, `primeLogAlgIndepConjecture_iff_ratFuncEquiv`, `linearIndependent_log_primes`, `primeLogAlgIndepConjecture_of_schanuelConjecture`, `PairwiseLogRatIndep`, `InvLogLinearIndepConjecture`, `invLogLinearIndepConjecture_of_primeLogAlgIndepConjecture`, `multiLeftmostDigitHom`, `not_surjective_multiLeftmostDigitHom_of_not_pairwiseLogRatIndep`, `surjective_multiLeftmostDigitHom_of_invLogLinearIndepConjecture`, `surjective_multiLeftmostDigitHom_of_primeLogAlgIndepConjecture`, `surjective_multiLeftmostDigitHom_of_schanuelConjecture` |

## Formalization Notes

1. **Boundary witness `(2, 3)` when $b_2 = 3$ in Theorem 1 (`integers.tex:299`, `arXiv:2603.03110v2`)**:
   - Under the standing assumptions of Section 2 and Theorem 1 ($B = (b_1, b_2)$ with distinct integers $b_1, b_2 \ge 3$ and $\ln b_1, \ln b_2$ rationally dependent), the text writes *"Since $a^c$ never belongs to the open interval $(\frac{1}{2}, 1)$, $d_B$ is not surjective since $(2, 3)$ is not contained in its image."* When $b_2 = 3$ (for example $B = (9, 3)$ with $a = 3, e_1 = 2, e_2 = 1$), the codomain of $d_B$ is $\{1, \dots, b_1 - 1\} \times \{1, \dots, b_2 - 1\} = \{1, \dots, 8\} \times \{1, 2\}$, so $(2, 3)$ does not belong to the codomain of $d_B$.
   - In [`TwoBaseJoint.lean`](Papers/arxiv_2603_03110/TwoBaseJoint.lean), `Papers.arxiv_2603_03110.not_mem_Icc_three_of_base_three` verifies all standing hypotheses for $B = (9, 3)$ together with $3 \notin \{1, \dots, 3 - 1\}$ and $(3, 2) \notin \mathrm{range}(d_{(9, 3)})$. Whenever $b_2 = 3$, distinctness $b_1 \neq b_2$ and $b_1 \ge 3$ ensure $b_1 \ge 4$, so $(3, 2)$ lies in the codomain $\{1, \dots, b_1 - 1\} \times \{1, \dots, b_2 - 1\}$ and is omitted from the range of $d_B$ because $(\frac{3}{2 + 1}, \frac{3 + 1}{2}) = (1, 2)$ contains no integer power $a^c$ for $a \ge 2$. `Papers.arxiv_2603_03110.not_surjective_jointLeftmostDigitHom2_of_not_linearIndependent_log` handles both $b_2 \ge 4$ (via $(2, 3)$) and $b_2 = 3$ (via $(3, 2)$), so Theorem 1 itself holds unconditionally as stated.

2. **Exponent and table-cell misprints for $B = (4, 8)$ in Example 1 (`integers.tex:251,262`, `arXiv:2603.03110v2`)**:
   - Line 251 writes *"If $B = (4, 8)$, then $a = 2, e_1 = 2, e_2 = 2$ and $b = 64$"* (whereas $8 = 2^3 \neq 2^2$, so $e_2 = 3$ and $b = 4^3 = 8^2 = 64$), and row `j_2 = 3`, column `j_1 = 1` of the table on line 262 lists `24-32` instead of `24-31` (since $d_4(32) = 2$ and $d_8(32) = 4$, placing $32$ in row `j_2 = 4`, column `j_1 = 2`, which lists `32-39`).
   - In [`TwoBaseJoint.lean`](Papers/arxiv_2603_03110/TwoBaseJoint.lean), `Papers.arxiv_2603_03110.example_four_eight_base_relations`, `Papers.arxiv_2603_03110.example_four_eight_table_cell_one_three`, `Papers.arxiv_2603_03110.leftmostDigit_four_thirtyTwo`, and `Papers.arxiv_2603_03110.example_four_eight_mem_range_iff` verify $4 = 2^2$, $8 = 2^3 \neq 2^2$, $S(4, 3, 1) \cap S(8, 2, 3) = \{24, \dots, 31\}$, $d_{(4, 8)}(32) = (2, 4)$, and that the range of $d_{(4, 8)}$ omits precisely the six pairs $(2, 3), (2, 6), (2, 7), (3, 2), (3, 4), (3, 5)$.
