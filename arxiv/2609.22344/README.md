# Formalization of `arXiv:2609.22344v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record minor statement discrepancies and notational conventions encountered while formalizing Shazali Abdalla Fadul, *A Criterion for classifying Elliptic curves that are unsolvable in the set integers $\mathbb{Z}^+$* (`arXiv:2609.22344v1`, compiled source `main__2_.tex`).

### 1. Sum-of-Two-Squares Characterization for Non-Square Integers (`\label{thm2}`, `main__2_.tex:104-110`)

- **Compiled source statement**: Theorem 2 states that if $m \in \mathbb{N}$ is not a perfect square, then $m = a^2 + b^2$ if and only if all prime factors of $m$ are not of the form $p = 4n - 1$.
- **Note**: The backward implication (if no prime factor of $m$ is congruent to $3 \pmod 4$, then $m = a^2 + b^2$) holds unconditionally. However, the literal forward implication fails when $m$ is not a perfect square yet is divisible by an even positive power of a prime $p \equiv 3 \pmod 4$. For example, $m = 18 = 3^2 + 3^2$ is not a perfect square and is a sum of two squares, yet it is divisible by the prime $p = 3 = 4(1) - 1$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2609_22344.exists_sq_add_sq_of_forall_prime_dvd_not_mod_four_eq_three` formalizes the unconditional backward implication.
  - `Papers.arxiv_2609_22344.eq_sq_add_sq_iff_of_not_isSquare` states the exact bidirectional characterization: $m = a^2 + b^2$ if and only if every prime factor $q \equiv 3 \pmod 4$ divides $m$ with even $q$-adic valuation.
  - `Papers.arxiv_2609_22344.not_prime_mod_four_eq_three_dvd_sq_add_sq` formalizes the coprime-sum consequence actually used in Theorem 3: when every prime factor of $|\alpha|$ is congruent to $1 \pmod 4$, no prime $q \equiv 3 \pmod 4$ divides $y^2 + \alpha^2$.
  - `Papers.arxiv_2609_22344.not_isSquare_eighteen_and_eq_sq_add_sq` verifies the concrete counterexample $m = 18$ directly in Lean.

### 2. Matrix Dimensions and Entry Subscript in Theorem 10 (`\label{thm10}`, `main__2_.tex:446-505`)

- **Compiled source statement**: Line 447 writes $A \in M_{4 \times 3}(\mathbb{Z})$ and $S = \{s_1, \dots, s_N\} \subset \mathbb{Z}^4$ (and line 492 writes $A \in M_{7 \times 3}(\mathbb{Z})$), whereas the displayed linear system (lines 449–456) and curve equations (lines 457–460) explicitly use a $3 \times 7$ matrix multiplying a $7$-component column vector $c = (c_1, \dots, c_7)^T \in \mathbb{Z}^7$. Furthermore, entry $(2, 7)$ of the displayed matrix (lines 451 and 496) is typeset as $4a_{37}$ (matching column $7$ of row $3$, and written $4a_{17}$ in lines 477 and 490).
- **Formalization**: `Papers.arxiv_2609_22344.coeffMatrix3x7` and `posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7` use the exact $3 \times 7$ integer matrix displayed in lines 449–456 acting on `Fin 7 → ℤ`. Because every entry in columns $5$–$7$ of rows $2$ and $3$ is divisible by $4$, the congruence modulo $4$ is unaffected by the coefficient subscript.

### 3. Transposed Matrix Dimensions in Theorems 11 and 12 (`\label{thm11}`, `main__2_.tex:508-533`; `\label{thm12}`, `main__2_.tex:547-572`)

- **Compiled source statement**: Lines 509 and 548 write $A \in M_{4 \times 6}(\mathbb{Z})$, whereas the displayed linear systems (lines 511–520 and 550–559) explicitly have $6$ rows and $4$ columns acting on $c = (c_1, c_2, c_3, c_4)^T \in \mathbb{Z}^4$.
- **Formalization**: `Papers.arxiv_2609_22344.coeffMatrix6x4` uses `Matrix (Fin 6) (Fin 4) ℤ` matching the explicit $6 \times 4$ matrix in lines 511–520 and 550–559.

### 4. Notational Conventions for $E(\mathbb{Z}^+)$ and Solution Sets (`\label{thm4}`–`\label{thm12}`)

- **Definition of $E(\mathbb{Z}^+)$**: In Theorems 4–8 and Lemmas 1–2, the prose clause "and $E(\mathbb{Z}^+)$ has positive integer points" introduces the notation $E(\mathbb{Z}^+)$ for the set of integer solutions $(x, y)$ satisfying $x > 1$ and $y \ge 1$ (`Papers.arxiv_2609_22344.posIntCubicPoints`), rather than imposing a nonemptiness hypothesis.
- **Solution families in Theorems 9–12**: The paper denotes solutions of the underdetermined linear systems by $S = \{s_1, \dots, s_N\}$ and writes $\{E_{s_i}(\mathbb{Z}^+)\}_{i=1}^N = \emptyset$ to express that every solution yields an empty positive-integer point locus. The formalization provides both the universal theorem over all integer solutions `c : Fin n → ℤ` and the finite-family formulation over any indexed collection `s : Fin N → (Fin n → ℤ)`.

## Source & Attribution

- **Title**: *A Criterion for classifying Elliptic curve that are unsolvable in the set integers* (compiled TeX title: *A Criterion for classifying Elliptic curves that are unsolvable in the set integers $\mathbb{Z}^+$*)
- **Author(s)**: Shazali Abdalla Fadul
- **Copyright**: Copyright © 2026 Shazali Abdalla Fadul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22344 (`arXiv:2609.22344v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all 14 numbered results (`\label{thm1}`–`\label{thm12}`, and `\label{lem2}`) of Shazali Abdalla Fadul's preprint `arXiv:2609.22344v1` (`main__2_.tex`). Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper studies integer points $(x, y)$ with $x > 1$ and $y \ge 1$ on cubic curves
$$E : y^2 = A x^3 + B x^2 + C x + D \qquad (A, B, C, D \in \mathbb{Z}),$$
establishing congruence and sum-of-two-squares criteria under which the locus $E(\mathbb{Z}^+) = \{(x, y) \in \mathbb{Z}^2 \mid x > 1,\, y \ge 1,\, y^2 = A x^3 + B x^2 + C x + D\}$ is empty, and extending these criteria to families of curves parameterized by integer linear systems $M c = b$.

## Module Structure & Correspondence

- `Papers/arxiv_2609_22344.lean`: Top-level entry point re-exporting all formalization modules.
- `Papers/arxiv_2609_22344/ElementaryCriteria.lean` (Section 2):
  - `\label{thm1}`: `Papers.arxiv_2609_22344.exists_prime_dvd_four_mul_sub_one` — every integer $n = 4m - 1$ ($m > 0$) has a prime factor $p \mid n$ with $p \equiv 3 \pmod 4$ and $p \le n$.
  - `\label{thm2}`: `Papers.arxiv_2609_22344.exists_sq_add_sq_of_forall_prime_dvd_not_mod_four_eq_three`, `eq_sq_add_sq_iff_of_not_isSquare`, and `not_prime_mod_four_eq_three_dvd_sq_add_sq` — Fermat's sum-of-two-squares results and absence of $3 \pmod 4$ prime divisors of $y^2 + \alpha^2$.
  - `\label{thm3}`: `Papers.arxiv_2609_22344.criterionPoly` and `sq_add_sq_ne_succ_mul_criterionPoly` — non-solvability of $y^2 + \alpha^2 = (x + 1) f(x)$ for $x > 1$.
- `Papers/arxiv_2609_22344/CurveCriteria.lean` (Sections 3 and 4):
  - `\label{thm4}`: `Papers.arxiv_2609_22344.not_mem_posIntCubicPoints_of_sq_add_sq_ne` — reduction of $E(\mathbb{Z}^+)$ to $y^2 + k^2 = (x + 1) f(x)$ when $k^2 = A - B + C - D$.
  - `\label{thm5}`: `Papers.arxiv_2609_22344.posIntCubicPoints_eq_empty` — general emptiness criterion $E(\mathbb{Z}^+) = \emptyset$.
  - `\label{thm6}`: `Papers.arxiv_2609_22344.posIntCubicPoints_monic_eq_empty` — monic specialization ($A = 1$).
  - `\label{thm7}`: `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_eq_empty` — short Weierstrass specialization ($A = 1, B = 0$).
  - `\label{lem1}`: `Papers.arxiv_2609_22344.posIntCubicPoints_shortWeierstrass_fourMulAddTwo_eq_empty` — specialization to $y^2 = x^3 + (4t + 2)x + D$.
  - `\label{thm8}`: `Papers.arxiv_2609_22344.posIntCubicPoints_unitDiscriminantParam_eq_empty` — specialization to $k = 1$.
  - `\label{lem2}`: `Papers.arxiv_2609_22344.posIntCubicPoints_primeSqParam_eq_empty` — specialization to $k = p$ for a prime $p \equiv 1 \pmod 4$.
- `Papers/arxiv_2609_22344/MatrixCriteria.lean` (Section 5):
  - `\label{thm9}`: `Papers.arxiv_2609_22344.coeffMatrix3x4`, `posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x4`, and `posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x4` — $3 \times 4$ linear system criterion.
  - `\label{thm10}`: `Papers.arxiv_2609_22344.coeffMatrix3x7`, `posIntCubicPoints_eq_empty_of_mulVec_coeffMatrix3x7`, and `posIntCubicPoints_family_eq_empty_of_mulVec_coeffMatrix3x7` — $3 \times 7$ linear system criterion.
  - `\label{thm11}`: `Papers.arxiv_2609_22344.coeffMatrix6x4`, `posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4`, and `posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4` — $6 \times 4$ coupled linear system criterion for pairs of cubic curves $(E_s, C_s)$.
  - `\label{thm12}`: `Papers.arxiv_2609_22344.posIntCubicPoints_pair_eq_empty_of_mulVec_coeffMatrix6x4_unit` and `posIntCubicPoints_pair_family_eq_empty_of_mulVec_coeffMatrix6x4_unit` — specialization to right-hand side $(1, -1, -1, 1, -1, -1)^T$.

See `## Formalization Notes` for minor statement discrepancies and notation clarifications in `arXiv:2609.22344v1`.
