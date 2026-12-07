# Decoding Algorithms for Tensor Codes (`arXiv:2604.16105v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Verified discrepancies between statements in the compiled preprint (`arXiv:2604.16105v1`) and the
formalized mathematical statements — together with compiling counterexamples and amended forms —
are documented in `## Formalization Notes`.

All line numbers and theorem labels below refer to the compiled source
`DecodingTensorCodes_submited_version.tex` (`arXiv:2604.16105v1`,
Eimear Byrne, Alain Couvreur, Lucien François).

### 1. Example 3.7 Evaluation Matrix (Subsection 3.1, lines 401–405)

- **Printed claim**: For $q = 2$, $n = 3$, $b \in \mathbb{F}_8$ with $b^3 = b + 1$, $a = b^3$,
  $\alpha = (a, a^2, a^4)$, and $f(X, Y) = a X^2 Y^4 + X Y^2 + a^2 X^2 Y$, the evaluation matrix
  $\mathrm{ev}(\overline{f(X, Y)})$ is printed as
  $$\begin{pmatrix} b^4 & b^5 & 1 \\ b^4 & 1 & b^4 \\ 1 & 0 & b^5 \end{pmatrix}.$$
- **Actual mathematical value**: Evaluating $f(\alpha_i, \alpha_j) = a \alpha_i^2 \alpha_j^4 +
  \alpha_i \alpha_j^2 + a^2 \alpha_i^2 \alpha_j$ at $(\alpha_0, \alpha_1, \alpha_2) =
  (b^3, b^6, b^5)$ yields the true evaluation matrix
  $$\begin{pmatrix} b^5 & b^3 & b^2 \\ b^3 & b^3 & 1 \\ b^5 & b^6 & b^2 \end{pmatrix},$$
  so **all 9 entries** differ from the printed matrix (`example3_7_ev` in
  `Papers/arxiv_2604_16105/BilinearizedQuotient.lean`).
- **Counterexample and formalization**: `example3_7_ev` (exact 3-by-3 evaluation matrix) and
  `example3_7_ev_counterexample` (entry-by-entry proof that `quotEvalEquiv ... i j ≠ printed i j`
  for all $i, j \in \mathrm{Fin}\,3$) in `Papers/arxiv_2604_16105/BilinearizedQuotient.lean`
  (with field existence witness `exists_field_example3_7`).

### 2. Proposition 3.9 Factor Order for $j = 1$ (Subsection 3.2, line 484)

- **Printed claim**: The isomorphism criterion for $\phi_j$ is stated uniformly for $j \in \{1, 2\}$
  as $\mathcal{S} = \llbracket 0, n - 1 \rrbracket \times \llbracket 0, \max \pi_j(\mathcal{S})
  \rrbracket$.
- **Counterexample and formalization**: For $j = 2$ (row map `phi2RowMap`), the condition is exact
  (`phi2RowMap_bijective_iff`). For $j = 1$ (column map `phi1ColMap`), the Cartesian factors are
  transposed: bijectivity holds if and only if
  $\mathcal{S} = \llbracket 0, \max \pi_1(\mathcal{S}) \rrbracket \times \llbracket 0, n - 1
  \rrbracket$ (`phi1ColMap_bijective_iff`). At $n = 2$, $\mathcal{S} = \{(0, 0), (0, 1)\}$ makes
  $\phi_1$ bijective while violating the printed factor order (`prop3_9_phi1_counterexample` in
  `Papers/arxiv_2604_16105/EvaluationCodes.lean`).

### 3. Example 3.33 Coordinates, Column Span, and Slice Space (Subsection 3.4, lines 831, 835–836)

- **Printed claims**: For $q = 3$, $n = 2$, $\mathbb{F}_3$-basis $\omega = (\omega_1, \omega_2)$
  of $\mathbb{F}_9$ (0-indexed `ω 0, ω 1` in Lean), and tensors
  $\Gamma_1 = (1, 1) \otimes (1, 2) \otimes (1, 2)$,
  $\Gamma_2 = (1, 1) \otimes (1, 1) \otimes (1, 1) + (0, 2) \otimes (1, 1) \otimes (1, 0)$, and
  $\Gamma_3 = (1, 0) \otimes (1, 0) \otimes (1, 0) + (0, 1) \otimes (0, 1) \otimes (1, 0) +
  (1, 0) \otimes (0, 1) \otimes (0, 1)$:
  1. Line 831 prints $\Gamma_1[2, 1, 1] = 0$.
  2. Line 835 prints $\mathcal{U}_2(M_2) = \mathrm{Span}((\omega_1 + \omega_1, \omega_2))$.
  3. Line 836 prints $\mathrm{ss}_1(\Gamma_3) = \mathrm{Span}(\left[\begin{smallmatrix} 1 & 0 \\
     0 & 0 \end{smallmatrix}\right], \left[\begin{smallmatrix} 0 & 1 \\ 1 & 0
     \end{smallmatrix}\right])$ and states that the only rank-$1$ matrices in
     $\mathrm{ss}_1(\Gamma_3)$ are scalar multiples of $\left[\begin{smallmatrix} 1 & 0 \\ 0 & 0
     \end{smallmatrix}\right]$.
- **Counterexamples & repairs** (all in `Papers/arxiv_2604_16105/TensorRank.lean`):
  1. $\Gamma_1[2, 1, 1] = 1 \cdot 1 \cdot 1 = 1 \ne 0$ (0-indexed `example3_33_Gamma1 1 0 0 = 1`,
     verified in `example3_33_Gamma1_erratum`).
  2. Both columns of $M_2 = \mathfrak{s}_\omega(\Gamma_2)$ are $(\omega_1 + \omega_2, \omega_2)$,
     so $\mathcal{U}_2(M_2) = \mathrm{Span}((\omega_1 + \omega_2, \omega_2))$ (0-indexed
     `![ω 0 + ω 1, ω 1]`), and $(\omega_1 + \omega_1, \omega_2)$ (0-indexed `![ω 0 + ω 0, ω 1]`)
     does not lie in $\mathcal{U}_2(M_2)$ (`example3_33_Gamma2_colSpan_erratum`).
  3. $\mathrm{Span}(\left[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\right],
     \left[\begin{smallmatrix} 0 & 1 \\ 1 & 0 \end{smallmatrix}\right])$ is $\mathrm{ss}_2(\Gamma_3)$
     (`sliceSpace2 example3_33_Gamma3`), whereas $\mathrm{ss}_1(\Gamma_3)$ (`sliceSpace1
     example3_33_Gamma3`) equals $\mathrm{Span}(\left[\begin{smallmatrix} 1 & 0 \\ 0 & 1
     \end{smallmatrix}\right], \left[\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\right])$,
     does not contain $\left[\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\right]$, and has
     rank-$1$ matrices strictly equal to nonzero scalar multiples of
     $\left[\begin{smallmatrix} 0 & 0 \\ 1 & 0 \end{smallmatrix}\right]$
     (`example3_33_Gamma3_sliceSpace1_erratum`; the conclusion $\mathrm{trank}(\Gamma_3) = 3$ remains
     true and is proved in `tensorRank3_example3_33_Gamma3`).

### 4. Proposition 3.34 Missing Modular Wrap-Around in $\mathcal{T}_{x, y, \mu}$ (Subsection 3.4, line 893)

- **Printed claim**: For $(x, y) \in \llbracket 0, n - 1 \rrbracket^2$ and
  $\mu \in \llbracket 0, n - 1 \rrbracket$, if $\mathcal{T}_{x, y, \mu}:= \{(r_1, r_2) \in
  \llbracket 0, n - 1 \rrbracket^2 \mid r_1 \ge x,\; r_2 \ge y,\; r_1 + r_2 \le x + y + \mu - 2\}$
  is disjoint from $\mathcal{S}$, then $d_{\mathrm{trank}}(\mathcal{C}_\alpha(\mathcal{S})) \ge \mu$.
- **Counterexample and formalization**: Without modular wrap-around modulo $n$, when $x + \mu > n + 1$ or
  $y + \mu > n + 1$ the set $\mathcal{T}_{x, y, \mu}$ is clipped by the boundary $r_1, r_2 < n$.
  At $n = 4$, $(x, y) = (3, 3)$, $\mu = 3$, and $\mathcal{S} = \llbracket 0, 2 \rrbracket \times
  \llbracket 0, 3 \rrbracket$, the clipped triangle $\mathcal{T}_{3, 3, 3} = \{(3, 3)\}$ is
  disjoint from $\mathcal{S}$, yet $\mathcal{C}_\alpha(\mathcal{S})$ contains non-zero codewords
  of tensor-rank $2 < 3$ (`prop3_34_clipped_triangle_counterexample` in
  `Papers/arxiv_2604_16105/TensorRankBounds.lean`). Defining the triangle via cyclic coordinates
  $((r_1 - x) \bmod n) + ((r_2 - y) \bmod n) < \mu - 1$ (`modRothTriangle`) gives the exact bound
  for all $(x, y)$ (`le_minTensorRankDist_evalRothCode_of_disjoint_modRothTriangle`), matching the
  non-clipped formula whenever $x + \mu \le n + 1$ and $y + \mu \le n + 1$
  (`le_minTensorRankDist_evalRothCode_of_disjoint_rothTriangle`).

### 5. Remark 4.4 Row-Rank Claim in Example 4.3 (Subsection 4.1, line 1055)

- **Printed claim**: Each row of $E_2 \in \mathbb{F}_{3^5}^{5 \times 5}$ in Example 4.3 has
  $\mathbb{F}_3$-rank at least $3$.
- **Actual value & impact**: Rows $4$ and $5$ (0-indexed rows `3` and `4`) of $E_2$ are
  $(\alpha_1, \alpha_2, 0, 0, \alpha_2)$ and $(\alpha_1, \alpha_2, 0, 0, \alpha_1)$, each of
  $\mathbb{F}_3$-rank exactly $2$ (`ex4_5_E2_row3_rank_eq` and `ex4_5_E2_row4_rank_eq` in
  `Papers/arxiv_2604_16105/FibreWiseDecoding.lean`). Because every row still has rank $\ge 2 > 1$,
  no row decodes to $0$ and the row-first asymmetry conclusion of Remark 4.4 holds
  (`exists_ex4_6_asymmetry`).

### 6. Lemma 4.6(ii) Lower $q$-Degree Bound (Subsection 4.2, line 1077)

- **Printed claim**: Every monomial in $f_\delta(Z)$ has $q$-degree at least $n - \delta$ (with
  $\mathscr{M}_{q, \mathbb{F}_{q^n}}[X, Y]$ written for $\mathscr{M}_{q, \mathbb{F}_{q^n}}[Z]$).
- **Counterexample and formalization**: For any $n \ge 1$, taking $V(Z) = Z$ and $N(X, Y) = X Y$ gives
  $V(f) = N$ for $f = X Y$, whose $\delta = 0$ diagonal part $f_0(Z) = Z$ has $q$-degree $0 < n$
  (`lemma4_8_counterexample` in `Papers/arxiv_2604_16105/LeftFactorization.lean`). The sharp
  necessary and sufficient lower bound is $\tau \ge -\delta$ (used in the paper's own proof at line
  1092 and proved equivalent in `exists_compBivar_eq_iff_diagPoly`).

### 7. Subsection 4.4 Square-Support Cardinality Coefficient (lines 1267, 1279–1284)

- **Printed claim**: Subsection 4.4 writes $|\llbracket 0, \mu \rrbracket^2 +
  \llbracket 0, t \rrbracket| = (\mu + 1)^2 + t(2\mu - 1)$ instead of $(\mu + 1)^2 + (2\mu + 1)t$
  (the correct formula $(\mu + 1)^2 + (2\mu + 1)t$ appears later at line 1457).
- **Counterexample & verification**: Even at $\mu = 0, t = 1$, $t(2\mu - 1) = -1 < 0$, whereas
  `card_sq_diagSetAdd` (`Papers/arxiv_2604_16105/RadicalDecoding.lean`) proves
  $|\llbracket 0, \mu \rrbracket^2 + \llbracket 0, t \rrbracket| = (\mu + 1)^2 + (2\mu + 1)t$.
  With the exact cardinality, the total dimension bound Equation (15) ($\le n^2$) holds for all
  $0 \le \mu \le n - 2$ and $t \le n - \mu - 1$ (`finrank_evalRothCode_add_finrank_errorPolyEval_le`).

### 8. Proposition 5.3 / Table 1 Code Dimensions (Subsection 5.2, line 1391)

- **Printed claim**: Table 1 lists the $L$-dimensions of
  $\mathcal{C}_\alpha(\llbracket 0, n - 1 \rrbracket \times \llbracket 0, n - 3 \rrbracket)$
  and $\mathcal{C}_\alpha(\llbracket 0, n - 3 \rrbracket^2)$ as $n(n - 3)$ and $(n - 3)^2$.
- **Counterexample and formalization**: Because $\llbracket 0, n - 3 \rrbracket$ has cardinality $n - 2$
  for $n \ge 3$, the exact dimensions are $n(n - 2)$ and $(n - 2)^2$
  (`finrank_evalRothCode_rect_sub_three`, `finrank_evalRothCode_sq_sub_three` in
  `Papers/arxiv_2604_16105/DecoderComparison.lean`). At $n = 3$, the true dimensions are $3 \ne 0$
  and $1 \ne 0$ (`table1_dim_counterexample`). (Line 1400 also refers to
  $\mathcal{C}_\alpha(\llbracket 0, n - 3 \rrbracket^2)$ after mentioning Algorithm 1 on
  $\llbracket 0, n - 1 \rrbracket \times \llbracket 0, n - 3 \rrbracket$; note that row-wise
  Algorithm 1' (`alg1RowDec`) achieves $T_n^{(1)}$ on $\llbracket 0, n - 1 \rrbracket \times
  \llbracket 0, n - 3 \rrbracket$ via `card_correctableErrsAlg1Row_rect_sub_three_ge`, whereas
  column-wise `alg1ColDec` on that rectangular support corrects only $E = 0$, proved in
  `correctableErrsAlg1_rect_sub_three_eq_singleton_zero`.)

### 9. Remark 5.4 Interpolant Variable Swap, Exact Count, and $q = 2$ Regime (Subsection 5.2, lines 1410–1429)

- **Printed claims**:
  1. Line 1418 defines $f(X, Y) = L_{n-1}(Y)^{q^{n-2}} f_n(X) + L_n(Y)^{q^{n-2}} f_{n-1}(X)$ for
     interpolating $\mathcal{I} = \{(i_1, i_2) \mid i_1 = n \lor (i_1 = n - 1 \land i_2 > 3)\}$.
  2. Line 1429 estimates the rank-1 factor count by $q^{n + (n - 2) + n}/(q - 1)^2$.
  3. Lines 1410–1411 state that the induced decoder on $\mathcal{C}^\star$ has a higher asymptotic
     lower bound on correctable errors than Algorithm 1 (with equal redundancy).
- **Counterexample and formalization**:
  1. As written at line 1418, $L_{n-1}(Y), L_n(Y)$ depend on $Y$ rather than $X$, causing the
     interpolant to vanish identically on $\mathcal{I}$ for targets such as $y_{(3, 0)} = 1$ at
     $n = 4$ (`remark5_4_poly_swap_counterexample` in `DecoderComparison.lean`). Swapping $X$ and
     $Y$ yields $L_{n-2}(X)^{q^{n-2}} f_{n-2}(Y) + L_{n-1}(X)^{q^{n-2}} f_{n-1}(Y)$, giving
     exact surjectivity and $\dim_L \mathcal{C}^\star = n^2 - 2n$ (`finrank_subcodeCStar`).
  2. Replacing $(q^{n-2} - 1)(q^n - 1)^2$ by $q^{3n - 2}$ overestimates finite-$n$ counts: at
     $q = 2, n = 4$, `natCard_cStarCorrectableErrs_rat` gives $676 \cdot 2^{20} < 2^{30}$
     (`remark5_4_count_counterexample` in `DecoderAsymptotics.lean`), while preserving the
     $n \to \infty$ asymptotic equivalent $q^{2n^2 - 2} / (q - 1)^2$ (`cStarCountSeq_isEquivalent`).
  3. Asymptotic domination $T_n^{(1)} = o(|\mathcal{E}_{\mathcal{C}^\star}|)$ holds for all
     $q \ge 3$ (`t1Seq_isLittleO_cStarCountSeq`), whereas for $q = 2$,
     $|\mathcal{E}_{\mathcal{C}^\star}| \sim_{n \to \infty} \frac{1}{4} T_n^{(1)}$ and
     $|\mathcal{E}_{\mathcal{C}^\star}| < T_n^{(1)}$ for $n = 4$ and all sufficiently large $n$
     (`remark5_4_q2_asymptotic_counterexample`).

### 10. Proposition 5.5 and Subsection 6.3 Boundary Conditions on $\mu$ (lines 1433–1451, 1655)

- **Printed claim**: Proposition 5.5 (`\label{prop:comparisonfibreradical}`, stated for arbitrary
  $\mathcal{C}_\alpha(\llbracket 0, \mu \rrbracket^2)$ and proof setting
  $\mu \in \llbracket 0, n - 2 \rrbracket$) asserts (1) existence of errors satisfying Equation (5)
  but failing Equation (11), and (2) existence of errors satisfying Equation (11) while failing
  Equation (5) for some $j \in \{1, 2\}$; Subsection 6.3 (line 1655) makes the corresponding claims
  for $\mu \in \llbracket 0, n - 1 \rrbracket$ (and cites Equation (22) instead of Equation (23)).
- **Counterexample and formalization**:
  - **Part 1 boundary ($\mu \in \{n - 2, n - 1\}$)**: When $\mu \in \{n - 2, n - 1\}$, the
    fibre-wise radius is $\lfloor (n - \mu - 1)/2 \rfloor = 0$, so every matrix satisfying
    Equation (5) (or Equation (20)) is $0$ and therefore also satisfies Equation (11) (or Equation
    (23)) (`prop5_5_part1_counterexample` in `DecoderComparison.lean`;
    `higherComparison_part1_counterexample` in `HigherOrderComparison.lean`). Part 1 holds for all
    $\mu + 3 \le n$ (`prop5_5_part1`, `tildeE1_spec`).
  - **Part 2 second-clause boundary ($\mu = n - 3$)**: When $\mu = n - 3$, $n - \mu - 1 = 2$ and
    $\lfloor (n - \mu - 1)/2 \rfloor = 1$. Any $E \ne 0$ has slice weights $\ge 1$, so
    $w_{\Sigma\mathrm{ss}}(E) \le 2$ forces $w_{\mathrm{fs}}(E) \le 1$, which implies every fibre
    in every direction has rank $\le 1$, satisfying Equation (5) for both $j = 1, 2$ and Equation
    (20) for all $j$ (`prop5_5_part2_counterexample`, `higherComparison_part2_counterexample`).
    Both the matrix witness $E_2$ and higher-order witnesses $\widetilde{E_2}, \widetilde{E_3}$
    hold for all $\mu + 4 \le n$ (`prop5_5_part2_witness`, `tildeE2_spec`, `tildeE3_spec`).

### 11. Proposition 5.9 Parameter Constraints (Subsection 5.4, lines 1476–1485)

- **Printed claim**: Assumes non-negative integer sequences $(R_n), (\mu_n)$ with
  $\mu_n = \lceil n - 1 - 2 R_n \rceil$ and $R_n \ge 2$ for every $n \ge 2$, and concludes Equation
  (18) ($|\{E \mid w_{\mathrm{ss}_1}(E) \le R_n, w_{\mathrm{ss}_2}(E) \le n, w_{\mathrm{fs}_3}(E)
  \le R_n\}| \ge q^{n R_n^2}$) without imposing $R_n \le n$.
- **Counterexample and formalization**:
  1. For $n \in \{2, 3, 4\}$ and $R_n \ge 2$, $n - 1 - 2 R_n < 0$, so no non-negative integer
     $\mu_n$ satisfies $\mu_n = \lceil n - 1 - 2 R_n \rceil$ (`prop5_8_counterexample` part 1 in
     `DecoderAsymptotics.lean`).
  2. When $1 \le n < R$, $q^{n R^2} > q^{n^3} = |L^{n \times n}|$, contradicting Equation (18)
     (`prop5_8_counterexample` part 2).
  3. Assuming $R \le n$ yields Equation (18) unconditionally (`prop5_8_eq15`), and assuming
     $R_n \ge \frac{3 + \sqrt{13}}{2}$ and $\mu_n = n - 1 - 2 R_n$ eventually as $n \to \infty$
     (which implies $R_n \le n$ eventually) proves the $\Omega(q^{n R_n^2})$ asymptotic lower
     bound (`prop5_8_bigOmega`), together with a constructive family witness
     `exists_finiteField_family_and_prop5_8_witness`.

### 12. Minor Notational Typographical Normalizations (Silently Resolved)

The following self-evident notational slips in the source TeX do not affect mathematical
validity once read according to context and are resolved directly in the Lean formalization:

- Corollary 4.11 proof (line 1174): writes $\max_{j \in \{1, 2\}} w_{\mathrm{ss}_j}(E)$ in place
  of $\min_{j \in \{1, 2\}} w_{\mathrm{ss}_j}(E)$, and Algorithm 4 (line 1195) searches $\delta \ge 1$
  rather than $\delta \ge 0$ (which omits only $E = 0$ when $\mu = n - 2$).
- Proposition 4.14(4) (line 1306) and Remark 4.15 (line 1333): write domain/codomain shorthand
  $\mathbb{F}_{q^n}^{n \times n} \times \mathbb{F}_{q^n}^{2n^2}$ and $\mathbb{F}_{q^n}^{n \times
  n}$ for maps into $\mathbb{F}_{q^n}^{n \times 2n}$ and $\mathbb{F}_{q^n}^{(\mu_2 + 1) \times n}$.
- Section 6 (lines 1548–1679): minor subscript/range slips ($\mathscr{M}_{n, \mathbb{F}_{q^n}}$,
  $X_n$ for $X_m$, $(\mathbb{F}_q^n)^{\otimes n}$ for $\mathbb{F}_{q^n} \otimes
  (\mathbb{F}_q^n)^{\otimes m}$, $\mathscr{M}_{q, \mathbb{F}_{q^n}}[X_1, \dots, X_m]$ at line
  1631, $w_{\mathrm{fs}_3}$ for $w_{\mathrm{fs}_{m+1}}$, $N(X, Y)$ in Algorithm 7,
  $\mathbb{F}_{q^n}^{n \times n}$ at line 1669, and "$t$ points" at line 1679 for $t$ shifted
  shells of cardinality $(\mu + 1)^m - \mu^m$).
- Appendix A Table 2 Row 3 (line 1736): writes $|I|$ for $|J|$ in the subset cardinality
  condition.

## Source & Attribution

- **Title**: *Decoding Algorithms for Tensor Codes*
- **Author(s)**: Eimear Byrne, Alain Couvreur, Lucien François
- **Copyright**: Copyright © 2026 Eimear Byrne, Alain Couvreur, Lucien François (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16105 (`arXiv:2604.16105v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes Eimear Byrne, Alain Couvreur, and Lucien François,
*"Decoding Algorithms for Tensor Codes"* (`arXiv:2604.16105v1`,
`DecodingTensorCodes_submited_version.tex`), strictly inside
`namespace Papers.arxiv_2604_16105`.

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, corollaries,
algorithms, and explicit counterexamples/witnesses across Sections 2–6 and Appendices B–C (plus
the TikZ slice diagrams in Figure 3 and summary properties in Table 1 / Table 2) are proved
without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only,
with zero external axiom pillars and zero open-conjecture hypotheses. (Note: Figure 4,
`Images/ImprovementBound.pdf`, is an empirical log-ratio plot and is omitted as non-theorem plot
output, while the general Equations (8) and (9) from which its ratios $N_2 / N_1$ are computed are
formalized in `FibreWiseDecoding.lean`.)

## Canonical Shared Carriers Reused

- `PaperLib.InformationTheory.Coding.FerrersDiagram` (`RankMetric.skewPolyEval`,
  `finrank_ker_skewPolyEval_le*`, `fixedPoints_eq_range_of_zpowers_eq_top`)
- `PaperLib.InformationTheory.Coding.SingletonBound`
  (`TauCeti.finrank_add_hammingMinDist_le_card_add_one`)
- `PaperLib.FieldTheory.Finite.LinearizedPolynomial` (`Polynomial.IsQLinearized`,
  `Submodule.subspacePolynomial`, `natDegree_subspacePolynomial`, `isQLinearized_subspacePolynomial`,
  `eval_subspacePolynomial_eq_zero_iff`)
- `PaperLib.LinearAlgebra.PiTensorProduct.Basic` (`PiTensorProduct.piFunEquiv`,
  `piFunEquiv_tprod_apply`, `piFunEquiv_symm_apply`, `PiTensorProduct.finrank_piTensorProduct`)
- `PaperLib.LinearAlgebra.PiTensorProduct.SegreCone` (`PiTensorProduct.HasTensorRankAtMost`,
  `PiTensorProduct.tensorRank`, `tensorRank_le_iff`, `tensorRank_eq_zero_iff`,
  `tensorRank_eq_one_iff`, `PiTensorProduct.coordSegreMap`)
- `PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial` (`qBinom`)
- `PaperLib.LinearAlgebra.FiniteDimensional.MatrixRankCount` (`Matrix.cardGL`,
  `Matrix.rankCount`, `Matrix.natCard_fin_rank_eq`, `Matrix.natCard_rank_eq`,
  `Matrix.rankCount_rat_eq_prod_div`, `Matrix.sum_rankCount_eq_pow`)
- `PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount` (`Submodule.natCard_finrank_eq`)
- `TauCeti.InformationTheory.Coding.LinearCode` (`TauCeti.LinearCode`, `Set.hammingMinDist`,
  `hammingNorm`) and `Mathlib` (`Asymptotics.IsEquivalent`, `Asymptotics.IsBigO`,
  `Asymptotics.IsLittleO`, `FiniteField.frobeniusAlgHom`, `FiniteField.Extension`,
  `Algebra.trace`, `AdjoinRoot`)

## Module Inventory (`Papers/arxiv_2604_16105.lean`)

1. `Preliminaries.lean` — Section 2: coordinate shifts, radicals of bilinear maps, Frobenius and
   trace-dual bases, vector rank metric, Moore matrices, Gabidulin codes and MRD distance,
   $3$-tensors `Tensor3` and $\mathfrak{s}_\omega$, slices, fibres, and Example 2.6.
2. `BilinearizedPolys.lean` — Subsection 3.1 & Lemma 3.16: `LinearizedPoly`, `BilinearizedPoly`,
   partial $q$-degrees, Example 3.2, evaluations, `compUni`, `compBivar`, left-module laws
   (Proposition 3.4), and composition coefficient formula.
3. `BilinearizedQuotient.lean` — Subsection 3.1: quotient modulo $U_{X, Y}$, `isoI1`, `isoI2`,
   evaluation factorisation $\mathrm{ev} = I_2 \circ I_1$ (Proposition 3.6), and Example 3.7.
4. `EvaluationCodes.lean` — Subsection 3.2: evaluation Roth-tensor codes $\mathcal{C}_\alpha(\mathcal{S})$,
   Gabidulin column/row fibres (Proposition 3.9), tensor-product isomorphism (Corollary 3.10),
   Roth's tensor code $\mathcal{C}(n, \mu, 3; q)$, matrix duality (Proposition 3.12), Remark 3.13,
   Lemma 3.14, and modular translation equivalence (Proposition 3.15).
5. `PolynomialRadicals.lean` — Subsection 3.3: unique row/column component decompositions,
   Proposition 3.17, and Corollary 3.18.
6. `Distances.lean` — Subsection 3.4: fibre weight $w_{\mathrm{fs}_3}$, slice weights
   $w_{\mathrm{ss}_1}, w_{\mathrm{ss}_2}$, row/column max-rank weights, metric laws, and code
   minimum distance bounds (Propositions 3.21 & 3.23, Lemma 3.22).
7. `TensorRank.lean` — Subsection 3.4: bridge to `PiTensorProduct.tensorRank`, basis invariance
   (Lemma 3.24), matrix tensor rank, Proposition 3.31, Corollary 3.32, and Example 3.33
   (Figure 2).
8. `TensorRankBounds.lean` — Subsection 3.4: Moore vanishing triangle lemma, Proposition 3.34,
   and Corollary 3.35.
9. `FibreWiseDecoding.lean` — Subsection 4.1: bounded-distance Gabidulin decoder `gabDec`,
   Algorithms 1, 1', and 2, Lemma 4.1, Theorem 4.2, Example 4.3, Equations (8)–(9), and Remark 4.4.
10. `LeftFactorization.lean` — Subsection 4.2 & Appendix B: diagonal decomposition (Lemma 4.6),
    Lemma B.1, Example B.2, and left Euclidean factorisation `algLeftFactor` (Algorithm 8).
11. `RadicalDecoding.lean` — Subsections 4.3–4.4: Problem 4.7, Theorem 4.9, Corollary 4.10,
    Algorithm 3, Corollary 4.11, Algorithm 4, Lemma 4.13, Equations (14)–(15), and
    $|\llbracket 0, \mu \rrbracket^2 + \llbracket 0, t \rrbracket|$.
12. `Interleaving.lean` — Subsection 4.5: vertically and horizontally interleaved codes
    (Equation (16)), Proposition 4.14 (1–4), and non-isometry Remark 4.15.
13. `TensorSliceCounting.lean` — Appendix C Step 1: rectangular $3$-tensors `Tensor3Rect`,
    slice-space characterization of tensor-rank $2$, and Landsberg fiber counts.
14. `TensorCounting.lean` — Subsection 5.1 & Appendix C: rank-1 and rank-2 tensor counts
    (Lemma 5.1, Equation (17)), Roth code dimensions, and rank-at-most-$R$ upper bounds (Lemma 5.8).
15. `DecoderComparison.lean` — Subsections 5.2–5.3: Remark 5.2, Proposition 5.3 & Table 1 finite-$n$
    bounds, Remark 5.4 ($\mathcal{C}^\star$ construction and unique decoding), and Proposition 5.5.
16. `DecoderAsymptotics.lean` — Subsections 5.2 & 5.4: Proposition 5.3 & Table 1 asymptotics,
    Remark 5.4 exact count and asymptotics, Corollary 5.7, Proposition 5.9, Remark 5.10, and
    interleaved quadratic-vs-linear asymptotic separation.
17. `HigherOrderCodes.lean` — Section 6 intro: $(m+1)$-tensors `TensorHigher` via
    `PiTensorProduct`, $\mathfrak{s}_\omega$, multilinearised $q$-polynomials, quotient by
    $U_{X_\bullet}$, and evaluation Roth-tensor codes $\mathcal{C}_\alpha(\mathcal{S})$.
18. `HigherOrderFibreDecoding.lean` — Section 6 intro & Subsection 6.1: higher-order weights,
    Proposition 6.1, product-code isomorphism, Algorithms $5^{[j]}$ and 6, and Proposition 6.3.
19. `HigherOrderLeftFactorization.lean` — Subsection 6.2: multilinear Frobenius composition
    `compMulti` and higher-order left Euclidean factorisation `algHigherLeftFactor`.
20. `HigherOrderRadical.lean` — Subsection 6.2: multilinear $t$-th radicals, higher-order
    Corollary 3.18, Problem 6.4, Theorem 6.5, Corollary 6.6, and Algorithm 7.
21. `HigherOrderComparison.lean` — Subsection 6.3 & Appendix Figure 3: tensor-rank weight
    bounds, decoder comparison, Example 6.7 ($\widetilde{E_1}, \widetilde{E_2}, \widetilde{E_3}$),
    Corollary 6.8, and $|\llbracket 0, \mu \rrbracket^m + \llbracket 0, t \rrbracket|$.
22. `RothDecoding.lean` — Subsection 3.2 (line 423), Subsection 5.1, and Table 2: Table 2 Row 4
    bounds (`algRadicalDecWithWeight_eq_some_of_matrixTensorRank_le`,
    `two_mul_min_add_one_le_minTensorRankDist`), general proof of Roth's Theorem 5 tensor-rank
    distance bound over every finite field including $q = 2$
    (`le_matrixTensorRank_of_mem_evalRothCode_rothSupport`, `le_tensorRank3_of_mem_rothCode`,
    `not_mem_rothParityPairs_one_two_zmod2`), `minTensorRankDist3`, and unique decoders
    `roth3Dec` / `roth3TensorDec` and `roth5Dec` / `roth5TensorDec` with $(q^n - 1)^3 / (q - 1)^2
    + 1$ and Equation (17) correctable-error lower bounds.
