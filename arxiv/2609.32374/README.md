# Matrix Solutions to the Diophantine Equation $X^4 + Y^4 = 2Z^4$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Swadhin Moharana and Pabitra Kumar Jena, *"Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$"* (`arXiv:2609.32374v1`, `main.tex`). Each item is paired with a compiling Lean 4 counterexample on canonical carriers in [`ErrataWitnesses.lean`](Papers/arxiv_2609_32374/ErrataWitnesses.lean) and a amended statement in the corresponding section module.

### 1. Theorem 2.1 (`main.tex` lines 120–126)

- **Source statement**: For $0 \ne u \in \mathbb{Z}$, $u \ne \pm t \in \mathbb{Z}$, and $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix} \in M_2(\mathbb{Z})$ with $\det(V) = 0$, the reduced equation (2.3) holds if and only if $U = \begin{pmatrix} x & y \\ z & w \end{pmatrix} \in M_2(\mathbb{Z})$ satisfies $x = w = k$, $y = -nv$, and $z = nt$ for some $n, k \in \mathbb{Z}$.
- **Note**: Because $V^2 = 0$, equation (2.3) is equivalent to $(UV + VU)^2 = 0$, which holds if and only if $\mathrm{tr}(UV + VU) = 0$ and $\det(UV + VU) = 0$. A direct computation gives
  $$UV + VU = \begin{pmatrix} 2ux + ty + vz & (x + w)v \\ (x + w)t & ty + vz - 2uw \end{pmatrix},$$
  so $\mathrm{tr}(UV + VU) = 2(u(x - w) + ty + vz)$ and $\det(UV + VU) = (u(x - w) + ty + vz)^2$ (using $u^2 + vt = 0$). Hence the exact necessary and sufficient condition is the single linear equation
  $$u(x - w) + ty + vz = 0.$$
  In the proof (`main.tex` line 145), the step *"If we choose $w = x$ we have $ty + vz = 0$"* specializes $w = x$ rather than proving necessity; furthermore, even when $x = w$, solutions to $ty + vz = 0$ only require $y = -nv / \gcd(v, t)$ and $z = nt / \gcd(v, t)$.
- **Counterexample (`erratum_thm2_1_counterexample`)**: Taking $u = 4, v = -2, t = 8$ gives $V = \begin{pmatrix} 4 & -2 \\ 8 & -4 \end{pmatrix}$ with $\det(V) = 0$, and $U = \begin{pmatrix} 0 & 1 \\ 4 & 0 \end{pmatrix}$ satisfies $u(x - w) + ty + vz = 0$ and hence equation (2.3), yet $U_{0,1} = 1$ cannot equal $-nv = 2n$ for any $n \in \mathbb{Z}$.
- **Formalized statement**: [`thm2_1_repaired_iff`](Papers/arxiv_2609_32374/OrderTwo.lean) establishes `IsReducedUVEq U V ↔ u * (U 0 0 - U 1 1) + t * U 0 1 + v * U 1 0 = 0`, while [`thm2_1_if`](Papers/arxiv_2609_32374/OrderTwo.lean) proves the sufficiency of the $(k, n)$-parameterized subfamily.

### 2. Example 2.2 (`main.tex` lines 161–173)

- **Source statement**: With $V = \begin{pmatrix} 2 & -1 \\ -4 & -2 \end{pmatrix}$ and $U = \begin{pmatrix} 3 & -2 \\ -8 & 3 \end{pmatrix}$, the text states that $U$ satisfies equation (2.3) and $X = U + V = \begin{pmatrix} 5 & -1 \\ -12 & 1 \end{pmatrix}$, $Y = U - V = \begin{pmatrix} 1 & -3 \\ -4 & 5 \end{pmatrix}$, $Z = U$ solves $X^4 + Y^4 = 2Z^4$.
- **Note**: With $V_{0,1} = -1$, one has $\det(V) = 2(-2) - (-1)(-4) = -8 \ne 0$, $U$ does not satisfy equation (2.3), and $U + V = \begin{pmatrix} 5 & -3 \\ -12 & 1 \end{pmatrix} \ne X$. Changing the $(0,1)$-entry of $V$ to $+1$ gives $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix}$ with $\det(V) = 0$, for which $U$ solves equation (2.3) and $U + V, U - V, U$ match the printed matrices $X, Y, Z$ verbatim.
- **Counterexample & verification**: [`erratum_example2_2_printed_sign_typo`](Papers/arxiv_2609_32374/ErrataWitnesses.lean) verifies the discrepancy for the printed sign, and [`example2_2_reduced`](Papers/arxiv_2609_32374/OrderTwo.lean) and [`example2_2_fermat`](Papers/arxiv_2609_32374/OrderTwo.lean) verify the corrected matrix $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix}$.

### 3. Corollary 2.3 (`main.tex` lines 175–186)

- **Source statement**: Under the hypotheses of Theorem 2.1, equation (2.3) has solutions if and only if $U = \begin{pmatrix} x & 0 \\ 0 & w \end{pmatrix}$ with $x = w = k \in \mathbb{Z}$.
- **Note**: Only the "if" direction holds; setting $y = z = 0$ in Theorem 2.1 restricts $U$ to diagonal solutions rather than characterizing all solutions.
- **Counterexample (`erratum_cor2_3_counterexample`)**: For $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix}$, the off-diagonal matrix $U = \begin{pmatrix} 0 & -1 \\ -4 & 0 \end{pmatrix}$ solves equation (2.3) without being scalar.
- **Formalized statement**: [`cor2_3_diagonal_iff`](Papers/arxiv_2609_32374/OrderTwo.lean) and [`cor2_3_diagonal_matrix_iff`](Papers/arxiv_2609_32374/OrderTwo.lean) prove the equivalence under the hypothesis that $U$ is diagonal ($y = z = 0$).

### 4. Corollary 2.4 (`main.tex` lines 188–199)

- **Source statement**: Under the hypotheses of Theorem 2.1, equation (2.3) has infinitely many solutions if and only if $U = \begin{pmatrix} x & y \\ 0 & w \end{pmatrix} \in M_2(\mathbb{Z})$ with $x = t$, $w = -t$, and $y = -2u$.
- **Note**: The proof sets $z = 0$ and $w = -x$ in $u(x - w) + ty + vz = 0$, obtaining $2ux + ty = 0$ and specializing $(x, y) = (t, -2u)$. For a general upper-triangular matrix $U = \begin{pmatrix} x & y \\ 0 & w \end{pmatrix}$, equation (2.3) holds if and only if $u(x - w) + ty = 0$, which admits many other solutions such as $U = I_2$.
- **Counterexample (`erratum_cor2_4_counterexample`)**: For $V = \begin{pmatrix} 2 & 1 \\ -4 & -2 \end{pmatrix}$, $U = I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ satisfies $U_{1,0} = 0$ and equation (2.3), while $U \ne \begin{pmatrix} kt & -2ku \\ 0 & -kt \end{pmatrix}$ for any $k \in \mathbb{Z}$.
- **Amended statements**: [`cor2_4_upperTriangular_iff`](Papers/arxiv_2609_32374/OrderTwo.lean) and [`cor2_4_upperTriangular_matrix_iff`](Papers/arxiv_2609_32374/OrderTwo.lean) prove the exact characterization $u(x - w) + ty = 0$ for upper-triangular $U$, [`cor2_4_upperTriangular_family`](Papers/arxiv_2609_32374/OrderTwo.lean) verifies the $(x, y, w) = (kt, -2ku, -kt)$ subfamily, and [`cor2_4_infinite_upperTriangular`](Papers/arxiv_2609_32374/OrderTwo.lean) proves infinitude for $u \ne 0$.

### 5. Remark 2.5 (`main.tex` lines 201–207)

- **Source statement**: For $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$ ($k \in \mathbb{Z}$), equation (2.3) holds if and only if $U = \begin{pmatrix} u & v \\ 0 & r \end{pmatrix}$ for $u, v, r \in \mathbb{Z}$.
- **Note**: For $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$ and $U = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in M_2(\mathbb{Z})$, one has $V^2 = 0$ and $UV + VU = \begin{pmatrix} kc & k(a + d) \\ 0 & kc \end{pmatrix}$, so the left-hand side of equation (2.3) evaluates to $(UV + VU)^2 = \begin{pmatrix} k^2 c^2 & 2 k^2 c(a + d) \\ 0 & k^2 c^2 \end{pmatrix}$. When $k = 0$, $V = 0$ and every $U \in M_2(\mathbb{Z})$ solves equation (2.3).
- **Counterexample (`erratum_rem2_5_zero_k_counterexample`)**: At $k = 0$, $U = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$ solves equation (2.3) with $U_{1,0} = 1 \ne 0$.
- **Amended statements**: [`rem2_5_iff_of_ne_zero`](Papers/arxiv_2609_32374/OrderTwo.lean) and [`rem2_5_matrix_iff_of_ne_zero`](Papers/arxiv_2609_32374/OrderTwo.lean) prove the equivalence under the assumption $k \ne 0$.

### 6. Remark 2.6 (`main.tex` lines 209–215)

- **Source statement**: For $V = \begin{pmatrix} k & k \\ k & k \end{pmatrix}$ ($k \in \mathbb{Z}$), equation (2.3) holds if and only if $U = \begin{pmatrix} u & -u \\ -u & u \end{pmatrix}$ for $u \in \mathbb{Z}$.
- **Note**: For $V = \begin{pmatrix} k & k \\ k & k \end{pmatrix}$ and $U = \begin{pmatrix} u & -u \\ -u & u \end{pmatrix}$, one has $UV = VU = 0$, so the first six terms of equation (2.3) vanish, leaving the seventh term $+V^4 = \begin{pmatrix} 8k^4 & 8k^4 \\ 8k^4 & 8k^4 \end{pmatrix}$. In fact, for any $U = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in M_2(\mathbb{Z})$, letting $M$ denote the left-hand side of equation (2.3), the linear combination $(M_{0,0} + M_{0,1} + M_{1,0} + M_{1,1}) - 3(M_{0,0} - M_{0,1} - M_{1,0} + M_{1,1})$ equals $4k^2(3(a + b + c + d)^2 + 8k^2)$, which over $\mathbb{Z}$ vanishes if and only if $k = 0$.
- **Counterexample (`erratum_rem2_6_counterexample`)**: At $k = 1$ and $u = 1$, $U = \begin{pmatrix} 1 & -1 \\ -1 & 1 \end{pmatrix}$ has the stated form yet fails both equation (2.3) and $(U + V)^4 + (U - V)^4 = 2U^4$.
- **Amended statements**: [`rem2_6_reduced_lhs_eq`](Papers/arxiv_2609_32374/OrderTwo.lean) evaluates the left-hand side of equation (2.3) on the zero-sum family as $\begin{pmatrix} 8k^4 & 8k^4 \\ 8k^4 & 8k^4 \end{pmatrix}$, and [`rem2_6_iff_eq_zero`](Papers/arxiv_2609_32374/OrderTwo.lean) proves `IsReducedUVEq U (mat2 k k k k) ↔ k = 0` for arbitrary $U \in M_2(\mathbb{Z})$.

### 7. Theorem 3.1 & Corollary 3.2 (`main.tex` lines 244–283)

- **Source statement**: For $V = \begin{pmatrix} 0 & j & 0 \\ 0 & 0 & j \\ 0 & 0 & 0 \end{pmatrix} \in M_3(\mathbb{Z})$ ($j = 1$ in Theorem 3.1; $j \ne 0$ in Corollary 3.2), $(U+V)^4 + (U-V)^4 = 2U^4$ holds if and only if $U = \begin{pmatrix} 0 & b & c \\ 0 & 0 & f \\ 0 & 0 & 0 \end{pmatrix}$ or $U = \begin{pmatrix} 0 & k & s \\ t & 0 & k \\ 0 & -t & 0 \end{pmatrix}$.
- **Note**: In Case 2 ($d \ne 0$), the proof derives $g = 0$, $h = -d$, $i = a$, and $2a^2 + (e + a)^2 + h(f - b) = 0$, i.e., $2a^2 + (e + a)^2 = d(f - b)$, and then specializes *"Setting $a = e = 0$ we get $f = b$"* (`main.tex` line 268), omitting all solutions with $(a, e) \ne (0, 0)$.
- **Counterexample (`erratum_thm3_1_cor3_2_counterexample`)**: Taking $j = 1$ and $U = \begin{pmatrix} 1 & 0 & 0 \\ 2 & -1 & 1 \\ 0 & -2 & 1 \end{pmatrix} \in M_3(\mathbb{Z})$ gives $2(1)^2 + (-1 + 1)^2 = 2 = 2(1 - 0)$, so $U$ satisfies both equation (2.3) and $(U+V)^4 + (U-V)^4 = 2U^4$, yet $U_{0,0} = 1 \ne 0$, so $U$ lies in neither claimed family.
- **Amended statements**: [`thm3_1_repaired_iff`](Papers/arxiv_2609_32374/OrderThree.lean), [`thm3_1_fermat_matrix_iff`](Papers/arxiv_2609_32374/OrderThree.lean), [`cor3_2_repaired_iff`](Papers/arxiv_2609_32374/OrderThree.lean), and [`cor3_2_fermat_matrix_iff`](Papers/arxiv_2609_32374/OrderThree.lean) prove the complete necessary and sufficient conditions $g = 0 \wedge h = -d \wedge i = a \wedge 2a^2 + (e + a)^2 = d(f - b)$ for $j = 1$ and arbitrary $j \ne 0$.

### 8. Theorem 4.2 & Example 4.3 (`main.tex` lines 335–351)

- **Source statement**: For the all-ones matrix $V = J_4 \in M_4(\mathbb{Z})$, Theorem 4.2 states that equation (2.3) has a solution if and only if $U$ has zero row and column sums, and Example 4.3 gives $U = \begin{pmatrix} 1 & 2 & -1 & -2 \\ -2 & 1 & 2 & -1 \\ -1 & -2 & 1 & 2 \\ 2 & -1 & -2 & 1 \end{pmatrix}$ as a solution.
- **Note**: When $U$ has zero row and column sums, $U J_4 = 0$ and $J_4 U = 0$, so the first six terms of equation (2.3) vanish; however, the seventh term $V^4 = J_4^4 = 64 J_4 \ne 0$ was omitted in the proof (`main.tex` line 344). More generally, for any $U \in M_4(\mathbb{Z})$ the sum of all sixteen entries of the seven-term reduced expression equals $48 \sum_{i,j} (U^2)_{i,j} + 12 (\sum_{i,j} U_{i,j})^2 + 1024 \equiv 1 \pmod{3}$, so **no** matrix $U \in M_4(\mathbb{Z})$ satisfies equation (2.3) or $(U + J_4)^4 + (U - J_4)^4 = 2U^4$.
- **Counterexample (`erratum_thm4_2_and_ex4_3_counterexample`)**: Proves that both $U = 0$ and Example 4.3's circulant matrix satisfy `HasZeroRowColSum U` while failing both equation (2.3) and $(U + J_4)^4 + (U - J_4)^4 = 2U^4$.
- **Amended statements**: [`thm4_2_allOnes_zeroRowColSum_eval`](Papers/arxiv_2609_32374/OrderFour.lean) proves the exact evaluation on zero-row-and-column-sum matrices, and [`thm4_2_not_isReducedUVEq_allOnes`](Papers/arxiv_2609_32374/OrderFour.lean) and [`thm4_2_not_isFermatFourTwoEq_allOnes`](Papers/arxiv_2609_32374/OrderFour.lean) prove that no $U \in M_4(\mathbb{Z})$ solves equation (2.3) or $(U+J_4)^4 + (U-J_4)^4 = 2U^4$.

### 9. Theorem 4.6 (`main.tex` lines 400–402)

- **Source statement**: For any $l \in \mathbb{Q} \setminus \{0, 2\}$ that is non-square and 4th-power-free, $[\mathbb{Q}(\sqrt[4]{l}) : \mathbb{Q}] = 4$.
- **Note**: By Capelli's theorem, $X^4 - l \in \mathbb{Q}[X]$ is irreducible if and only if $l$ is neither a square in $\mathbb{Q}$ nor of the form $-4b^4$ for $b \in \mathbb{Q}$ (Sophie Germain's identity $X^4 + 4b^4 = (X^2 - 2bX + 2b^2)(X^2 + 2bX + 2b^2)$). The hypothesis $l \ne -4b^4$ is omitted in Theorem 4.6 (whereas $l \ne 2$ only ensures $C_l^4 = (2 - l)I_4 \ne 0$, equivalently $\det(C_l) \ne 0$).
- **Counterexample (`erratum_thm4_6_sophie_germain_counterexample`)**: For $l = -4 \in \mathbb{Q} \setminus \{0, 2\}$ (non-square and 4th-power-free), $\alpha = 1 + i \in \mathbb{C}$ satisfies $\alpha^4 = -4$ and $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 2 \ne 4$.
- **Amended statements**: [`thm4_6_finrank_eq_four`](Papers/arxiv_2609_32374/RadicalExtensions.lean) and [`thm4_6_extension_and_infinite_solutions`](Papers/arxiv_2609_32374/RadicalExtensions.lean) establish $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 4$ under Capelli's two conditions ($\neg \mathrm{IsSquare}(l)$ and $\forall b \in \mathbb{Q}, -4b^4 \ne l$), and [`thm4_6_finrank_eq_four_of_pos`](Papers/arxiv_2609_32374/RadicalExtensions.lean) deduces $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 4$ whenever $l > 0$ is non-square.

### 10. Theorem 4.7 (`main.tex` lines 416–419)

- **Source statement**: For any non-square, 4th-power-free $l_1, l_2 \in \mathbb{Q} \setminus \{0\}$ with $l_1 \ne 2l_2$ and $\sqrt[4]{l_2} \notin \mathbb{Q}(\sqrt[4]{l_1})$, the extension $\mathbb{Q}(\sqrt[4]{l_1}, \sqrt[4]{l_2})$ has degree $16$ over $\mathbb{Q}$.
- **Note**: Even when $l_1, l_2 > 0$ are non-square and 4th-power-free with $l_1 \ne 2l_2$ and $\sqrt[4]{l_2} \notin \mathbb{Q}(\sqrt[4]{l_1})$, the polynomial $X^4 - l_2$ can factor into two quadratics over $\mathbb{Q}(\sqrt[4]{l_1})$ if $l_2$ becomes a square in $\mathbb{Q}(\sqrt[4]{l_1})$ (i.e., $\sqrt{l_2} \in \mathbb{Q}(\sqrt[4]{l_1})$).
- **Counterexample (`erratum_thm4_7_biquadratic_collapse_counterexample`)**: Taking $l_1 = 2$ and $l_2 = 18 = 2 \cdot 3^2$, in $\mathbb{R}$ the positive fourth roots $\alpha_1 = 2^{1/4}$ and $\alpha_2 = 18^{1/4}$ satisfy $\alpha_2 \notin \mathbb{Q}(\alpha_1)$ yet $\alpha_2^2 = 3\alpha_1^2 \in \mathbb{Q}(\alpha_1)$, giving $[\mathbb{Q}(\alpha_1, \alpha_2) : \mathbb{Q}] = 8 \ne 16$.
- **Amended statements**: [`thm4_7_finrank_eq_sixteen`](Papers/arxiv_2609_32374/RadicalExtensions.lean) and [`thm4_7_extension_and_infinite_solutions`](Papers/arxiv_2609_32374/RadicalExtensions.lean) establish $[\mathbb{Q}(\alpha_1, \alpha_2) : \mathbb{Q}] = 16$ when $X^4 - l_2$ satisfies Capelli's irreducibility conditions over $\mathbb{Q}(\alpha_1)$ ($\neg \mathrm{IsSquare}(l_2)$ in $\mathbb{Q}(\alpha_1)$ and $\forall b \in \mathbb{Q}(\alpha_1), -4b^4 \ne l_2$), with joint non-vacuity verified for $(l_1, l_2) = (2, 3)$ in [`thm4_7_example_two_three`](Papers/arxiv_2609_32374/RadicalExtensions.lean).

## Source & Attribution

- **Title**: *Matrix Solutions to the Diophantine equation $X^4+ Y^4=2Z^4$*
- **Author(s)**: Swadhin Moharana, Pabitra Kumar Jena
- **Copyright**: Copyright © 2026 Swadhin Moharana, Pabitra Kumar Jena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32374 (`arXiv:2609.32374v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all original definitions, algebraic reductions, examples, remarks, corollaries, and theorems in Sections 2–4 of Moharana and Jena (`arXiv:2609.32374v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Scalar Equation and Noncommutative Algebraic Reduction (Section 2, Eqs. (2.1)–(2.4))**:
  - Triviality of integer solutions to $u^4 + v^4 = 2t^4$ ($\pm u = \pm v = \pm t$).
  - Under the substitution $X = U + V$, $Y = U - V$, $Z = U$, the matrix Diophantine equation $X^4 + Y^4 = 2Z^4$ over any 2-torsion-free ring is equivalent to the seven-term reduced equation
    $$U^2V^2 + UVUV + UV^2U + VU^2V + VUVU + V^2U^2 + V^4 = 0,$$
    with further simplifications when $V^4 = 0$ or $V^2 = 0$.
- **Order $2 \times 2$ Integer Matrix Solutions (Section 2)**: Complete characterization for traceless singular matrices $V = \begin{pmatrix} u & v \\ t & -u \end{pmatrix}$ ($\det V = 0$) and strictly upper-triangular nilpotent matrices $V = \begin{pmatrix} 0 & k \\ 0 & 0 \end{pmatrix}$ ($k \ne 0$), characterization for all-equal matrices $V = \begin{pmatrix} k & k \\ k & k \end{pmatrix}$ over $\mathbb{Z}$ ($k = 0$), infinite families of solutions to $X^4 + Y^4 = 2Z^4$ in $M_2(\mathbb{Z})$, and infinite families for $X^n + Y^n = 2Z^n$ for every even $n \in \mathbb{N}$.
- **Order $3 \times 3$ Integer Matrix Solutions (Section 3)**: Complete classification of solutions to $(U+V)^4 + (U-V)^4 = 2U^4$ for nilpotent Jordan blocks $V = \begin{pmatrix} 0 & j & 0 \\ 0 & 0 & j \\ 0 & 0 & 0 \end{pmatrix}$ ($j \ne 0$), and an infinite cyclic permutation family in $M_3(\mathbb{Z})$.
- **Order $4 \times 4$ Solutions over $\mathbb{Z}$ and Quartic / Degree-16 Radical Extensions (Section 4)**: Block upper-triangular solutions for $V = \begin{pmatrix} 0_2 & k I_2 \\ 0_2 & 0_2 \end{pmatrix}$, exact evaluation and universal impossibility over $M_4(\mathbb{Z})$ for the all-ones matrix $J_4$, two infinite families in $M_4(\mathbb{Z})$, degree-4 radical extensions $\mathbb{Q}(\sqrt[4]{l})$ (using Capelli's irreducibility criterion for $X^4 - l$ when $l$ is non-square and not of the form $-4b^4$) with infinite matrix families in $M_4(\mathbb{Q}(\sqrt[4]{l}))$, and degree-16 radical extensions $\mathbb{Q}(\sqrt[4]{l_1}, \sqrt[4]{l_2})$ with infinite matrix families in $M_4(\mathbb{Q}(\sqrt[4]{l_1}, \sqrt[4]{l_2}))$ and a concrete joint non-vacuity witness $(l_1, l_2) = (2, 3)$.

Section 1 (`Introduction and Motivations`) surveys historical background and quotes three external background theorems from Mallick and Mishra (2026a) involving matrix sets $G_2(d)$ and $G_2(d, l)$ whose definitions appear outside `main.tex` and are not used in Sections 2–4; all original definitions, examples, remarks, corollaries, and theorems of `arXiv:2609.32374v1` (Sections 2–4) are formalized here. Where a statement in Sections 2–4 requires a sharpened hypothesis or corrected characterization, both the amended theorem and a machine-checked counterexample on canonical carriers are formalized; see `## Formalization Notes`.

## Module Map

| Source Section / Item | Lean Module | Key Declarations (`Papers.arxiv_2609_32374.*`) |
| --- | --- | --- |
| Eqs. (2.1)–(2.4), scaling invariance | [`Reduction.lean`](Papers/arxiv_2609_32374/Reduction.lean) | `scalar_fermat_four_two_eq_iff`, `IsFermatPowTwoEq`, `IsFermatFourTwoEq`, `IsReducedUVEq`, `isFermatFourTwoEq_add_sub_iff_isReducedUVEq`, `isReducedUVEq_iff_anticomm_sq_eq_zero_of_sq_eq_zero`, `infinite_isFermatFourTwoEq_of_ne_zero` |
| Theorem 2.1, Example 2.2, Corollaries 2.3–2.4, Remarks 2.5–2.6, Theorem 2.7, Corollary 2.8 | [`OrderTwo.lean`](Papers/arxiv_2609_32374/OrderTwo.lean) | `thm2_1_if`, `thm2_1_repaired_iff`, `example2_2_reduced`, `example2_2_fermat`, `cor2_3_diagonal_iff`, `cor2_3_diagonal_matrix_iff`, `cor2_4_upperTriangular_iff`, `cor2_4_upperTriangular_matrix_iff`, `cor2_4_infinite_upperTriangular`, `rem2_5_iff_of_ne_zero`, `rem2_5_matrix_iff_of_ne_zero`, `rem2_6_family_iff_eq_zero`, `rem2_6_iff_eq_zero`, `thm2_7_family`, `thm2_7_infinite_solutions`, `cor2_8_even_pow_family`, `cor2_8_even_pow_infinite_solutions` |
| Theorem 3.1, Corollary 3.2, Theorem 3.3 | [`OrderThree.lean`](Papers/arxiv_2609_32374/OrderThree.lean) | `thm3_1_repaired_iff`, `thm3_1_fermat_matrix_iff`, `thm3_1_family1_if`, `thm3_1_family2_if`, `cor3_2_repaired_iff`, `cor3_2_fermat_matrix_iff`, `thm3_3_family`, `thm3_3_infinite_solutions` |
| Theorems 4.1–4.2, Example 4.3, Theorems 4.4–4.5 | [`OrderFour.lean`](Papers/arxiv_2609_32374/OrderFour.lean) | `thm4_1_block_upper_triangular`, `thm4_2_allOnes_zeroRowColSum_eval`, `thm4_2_not_isReducedUVEq_allOnes`, `thm4_4_family`, `thm4_4_infinite_solutions`, `thm4_5_companion_family`, `thm4_5_infinite_solutions` |
| Theorems 4.6–4.7 | [`RadicalExtensions.lean`](Papers/arxiv_2609_32374/RadicalExtensions.lean) | `IsFourthPowerFreeRat`, `thm4_6_finrank_eq_four`, `thm4_6_base_solution`, `thm4_6_infinite_solutions`, `thm4_6_extension_and_infinite_solutions`, `thm4_7_finrank_eq_sixteen`, `thm4_7_base_solution`, `thm4_7_infinite_solutions`, `thm4_7_extension_and_infinite_solutions`, `thm4_7_example_two_three` |
| Counterexamples for `## Formalization Notes` | [`ErrataWitnesses.lean`](Papers/arxiv_2609_32374/ErrataWitnesses.lean) | `erratum_thm2_1_counterexample`, `erratum_example2_2_printed_sign_typo`, `erratum_cor2_3_counterexample`, `erratum_cor2_4_counterexample`, `erratum_rem2_5_zero_k_counterexample`, `erratum_rem2_6_counterexample`, `erratum_thm3_1_cor3_2_counterexample`, `erratum_thm4_2_and_ex4_3_counterexample`, `erratum_thm4_6_sophie_germain_counterexample`, `erratum_thm4_7_biquadratic_collapse_counterexample` |
| Root re-export | [`../arxiv-2609.32374.lean`](Papers/arxiv_2609_32374/) | Re-exports all modules above |
