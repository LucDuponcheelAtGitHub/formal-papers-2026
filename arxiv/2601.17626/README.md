# Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications (`arXiv:2601.17626v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a `sorry`-free Lean 4 formalization of every section, definition, example,
remark, lemma, proposition, theorem, and corollary of `arXiv:2601.17626v1`, with all declarations
isolated inside `namespace Papers.arxiv_2601_17626`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Four minor statement discrepancies encountered while formalizing Somphong Jitman and Wannarut
Rungrottheera, *Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and
Applications* (`arXiv:2601.17626v1`) — a repeated quotient expression on the final line of
Corollary 2.4, a row-vs.-column submatrix notation slip in Theorem 2.6, an index/sign convention in
Proposition 2.7 (which cancels in Theorem 2.8), and positive-characteristic binomial vanishing in
Proposition 3.5 over non-prime finite fields — are documented below together with the corresponding
Lean 4 counterexamples and amended statements.

---

### 1. Corollary 2.4 (Section 2.2, line 375)

- **Source location (`arXiv:2601.17626v1`)**: `main.tex`, Section
  2.2, Corollary 2.4, item 2, lines 370–375.
- **Note**: For the all-ones homogeneous polynomial $p(x, y) = \sum_{i=0}^k x^{k-i} y^i$,
  line 372 states the geometric-sum identity
  $$p(a_r, b_s) = \frac{a_r^{k+1} - b_s^{k+1}}{a_r - b_s} \qquad (a_r \neq b_s),$$
  which is accurate. In the immediately following clause on lines 374–375, however, the matrix is
  written as $\bigl[\frac{a_r^{k+1} - (-b_s)^{k+1}}{a_r + b_s}\bigr]$ on the domain $a_r \neq b_s$
  (matching the alternating-sign quotient from Corollary 2.5 on line 402 rather than the quotient
  from line 372). For $k = 1$, $n = 2$, $\mathbf{a} = (2, 3) \in \mathbb{C}^2$, and
  $\mathbf{b} = (0, 1) \in \mathbb{C}^2$ (so $\mathbf{a}$ and $\mathbf{b}$ each have pairwise
  distinct entries and satisfy both $a_r \neq b_s$ and $a_r + b_s \neq 0$ for all $r, s$), entry
  $(1, 2)$ satisfies $p(a_1, b_2) = 2 + 1 = 3 = (2^2 - 1^2) / (2 - 1)$, whereas
  $(a_1^2 - (-b_2)^2) / (a_1 + b_2) = (4 - 1) / (2 + 1) = 1 \neq 3$.
- **Lean counterexample**: `Papers.arxiv_2601_17626.allOnesHomogeneous_line375_counterexample` in
  `Papers/arxiv_2601_17626/Borderline.lean`.
- **Formalized statement**: `Papers.arxiv_2601_17626.eval_allOnesHomogeneous_eq_div`,
  `Papers.arxiv_2601_17626.evalMatrix_allOnesHomogeneous_eq_div_matrix`, and
  `Papers.arxiv_2601_17626.det_quotientMatrix_sub_succ` in
  `Papers/arxiv_2601_17626/Borderline.lean` establish agreement with
  $\bigl[(a_r^{k+1} - b_s^{k+1}) / (a_r - b_s)\bigr]$ and its borderline determinant whenever
  $a_r \neq b_s$ for all $r, s$.

---

### 2. Theorem 2.6 (Section 2.3, line 430)

- **Source location (`arXiv:2601.17626v1`)**: `main.tex`, Section
  2.3, Theorem 2.6 (Cauchy–Binet formula), lines 426–432.
- **Note**: For $m \le n$, an $m \times n$ matrix $A$, and an $n \times m$ matrix $B$, the printed
  formula writes $\det(AB) = \sum_I \det(A(:, I)) \det(B(:, I))$, where $M(:, I)$ denotes column
  selection. Since $B$ has $n$ rows and $m$ columns, selecting an $m$-subset $I \subseteq
  \{1, \dots, n\}$ from $B$ selects **rows** $B(I, :)$ rather than columns $B(:, I)$; column
  selection $B(:, I)$ applies instead to $\det(AB^T)$ when $B$ is $m \times n$ (the form used in
  Equation (2)).
- **Formalized statements**: `Papers/arxiv_2601_17626/Rectangular.lean` proves both the standard
  product form `Papers.arxiv_2601_17626.cauchyBinet_det_mul` for $\det(AB)$ using row selection
  `B.submatrix I id`, and the transposed form
  `Papers.arxiv_2601_17626.det_mul_transpose_eq_sum_fin_orderEmb` for $\det(AB^T)$ using column
  selection `B.submatrix id I`.

---

### 3. Proposition 2.7 (Section 2.3, lines 490–497)

- **Source location (`arXiv:2601.17626v1`)**: `main.tex`, Section
  2.3, Proposition 2.7, lines 490–497, citing I. G. Macdonald,
  *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press, 1995, Ch. I, §3,
  p. 41, (3.6).
- **Note**: Line 495 writes
  $$\det[a_r^{e_j}]_{r,j=1}^n = \prod_{1 \le r < r' \le n} (a_{r'} - a_r) \, \det\bigl[H_{e_j - (n - j)}(\mathbf{a})\bigr]_{j=1}^n$$
  for $e_1 > \dots > e_n \ge 0$, displaying a single matrix index $j$ inside the $n \times n$
  determinant on the right-hand side. If read literally as an $n \times n$ matrix whose $(i, j)$
  entry is $H_{e_j - (n - j)}(\mathbf{a})$ independent of the row index $i$, all $n$ rows coincide
  and the right-hand determinant vanishes for every $n \ge 2$. Under the standard two-index
  Jacobi–Trudi matrix $\bigl[H_{e_i - (n - j)}(\mathbf{a})\bigr]_{i,j=1}^n$ (with partition parts
  $\lambda_i = e_i - (n - i)$ so $\lambda_i - i + j = e_i - (n - j)$ as in Macdonald, Ch. I, §3,
  (3.4) and (3.6)), Macdonald normalizes the bialternant denominator by the descending Vandermonde
  determinant $\det[a_r^{n - j}]_{r,j=1}^n = \prod_{1 \le r < r' \le n} (a_r - a_{r'}) =
  (-1)^{\binom{n}{2}} \prod_{1 \le r < r' \le n} (a_{r'} - a_r)$. Relative to the ascending
  Vandermonde factor $\prod_{1 \le r < r' \le n} (a_{r'} - a_r)$ written on line 495, the Macdonald
  Jacobi–Trudi determinant therefore carries the sign $(-1)^{\binom{n}{2}}$: for $n = 2$,
  $e = (1, 0)$, and $\mathbf{a} = (0, 1) \in \mathbb{C}^2$, one has
  $\det\begin{bmatrix} 0^1 & 0^0 \\ 1^1 & 1^0 \end{bmatrix} = -1$, whereas
  $(1 - 0) \det\begin{bmatrix} H_0(\mathbf{a}) & H_1(\mathbf{a}) \\ H_{-1}(\mathbf{a}) & H_0(\mathbf{a}) \end{bmatrix} =
  1 \cdot \det\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix} = +1$.
  Note that in Theorem 2.8 (lines 501–536), applying the Macdonald-shifted
  formula simultaneously to $(k - i_u)$ and to $i_u$ introduces two factors of
  $(-1)^{\binom{n}{2}}$ whose product is $+1$, so Theorem 2.8 holds with the exact sign stated in
  the paper.
- **Lean counterexamples**:
  `Papers.arxiv_2601_17626.genVandermonde_unsigned_macdonald_counterexample_complex` and
  `Papers.arxiv_2601_17626.genVandermonde_single_index_counterexample_complex` in
  `Papers/arxiv_2601_17626/Rectangular.lean`.
- **Amended statements**: `Papers/arxiv_2601_17626/Rectangular.lean` proves both the signed
  Macdonald-shift identity
  `Papers.arxiv_2601_17626.det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald`
  (and `Papers.arxiv_2601_17626.det_genVandermonde_of_strictAnti` under $e_1 > \dots > e_n$) and
  the sign-free ascending-shift identity
  `Papers.arxiv_2601_17626.det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt`
  (using $(i, j) \mapsto H_{e_j - (i - 1)}(\mathbf{a})$) for arbitrary nonnegative integer
  exponents over any commutative ring, followed by both forms of Theorem 2.8
  (`Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald`
  and
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt`).

---

### 4. Proposition 3.5 (Section 3.3, lines 768–798)

- **Source location (`arXiv:2601.17626v1`)**: `main.tex`, Section
  3.3, Proposition 3.5, lines 768–798.
- **Note**: For a finite field $\mathbb{F}_q$ of order $q$, $n \le k + 1$, coefficients
  $\alpha_i \in \mathbb{F}_q \setminus \{0\}$ ($0 \le i \le k$), and
  $p(x, y) = \sum_{i=0}^k \alpha_i (x + y)^i$, Proposition 3.5 asserts that for independent uniform
  $\mathbf{a}, \mathbf{b} \in \mathbb{F}_q^n$,
  $$\Pr\bigl(\det(A_{\mathbf{a}, \mathbf{b}}(p(x, y))) = 0\bigr) \le \frac{nk}{q}.$$
  The proof on lines 783–786 deduces non-vanishing of the polynomial
  $\det(A_{\mathbf{X}, \mathbf{Y}}(p))$ from $\det(R C_p) = \alpha_k^n \prod_{i=0}^k \binom{k}{i}$
  using $\alpha_i \neq 0$, overlooking that over a finite field of prime characteristic
  $\mathrm{char}(\mathbb{F}_q) \le k$ the binomial coefficients $\binom{k}{i}$ can vanish in
  $\mathbb{F}_q$ (and that for $n < k + 1$ the Vandermonde factors are $n \times (k + 1)$
  rectangular matrices, so one instead inspects an $n \times n$ minor of $C_p$). For example, over
  $\mathbb{F}_8 = \mathrm{GF}(2^3)$ ($q = 8$, characteristic $2$) with $k = 2$, $n = 3 \le k + 1$,
  and $\alpha_0 = \alpha_1 = \alpha_2 = 1 \in \mathbb{F}_8 \setminus \{0\}$, one has
  $(x + y)^2 = x^2 + y^2$, so $p(x, y) = (1 + x + x^2) + (y + y^2)$ has rank at most $2 < 3$ and
  $\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0$ for every $(\mathbf{a}, \mathbf{b}) \in \mathbb{F}_8^3
  \times \mathbb{F}_8^3$. Thus $\Pr(\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0) = 1$, exceeding
  $nk / q = 6 / 8 = 3 / 4$.
- **Lean counterexample**: `Papers.arxiv_2601_17626.sumOfAddPow_galoisField_eight_counterexample`
  in `Papers/arxiv_2601_17626/FiniteFields.lean` (establishing equality to `1` for both the
  counting ratio and the independent uniform product measure).
- **Amended statements**: `Papers/arxiv_2601_17626/FiniteFields.lean` proves that whenever
  $(\binom{k}{i} : \mathbb{F}_q) \neq 0$ for all $0 \le i < n$ (and $\alpha_k \neq 0$), the
  anti-triangular $n \times n$ minor of $C_p$ on rows $\{0, \dots, n - 1\}$ and columns
  $\{k + 1 - n, \dots, k\}$ is nonzero
  (`Papers.arxiv_2601_17626.evalMatrixDetPoly_toSumForm_ne_zero`), yielding the Schwartz–Zippel
  bound $\Pr(\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0) \le nk / q$ for all $n \le k + 1$ both as a
  normalized counting ratio
  (`Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_eq_zero_div_le`,
  `Papers.arxiv_2601_17626.card_det_evalMatrix_sumOfAddPow_eq_zero_div_le`) and under independent
  uniform product measures
  (`Papers.arxiv_2601_17626.measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le`,
  `Papers.arxiv_2601_17626.measureReal_det_evalMatrix_sumOfAddPow_le_of_indepFun`). In particular,
  the bound holds whenever $k < \mathrm{char}(\mathbb{F}_q)$
  (`Papers.arxiv_2601_17626.measureReal_prod_uniformOfFinset_det_evalMatrix_sumOfAddPow_le_of_lt_ringChar`),
  and holds **unconditionally** over every prime field $\mathbb{F}_p$ (`ZMod p`) for all
  $n \le k + 1$ (`Papers.arxiv_2601_17626.natCard_det_evalMatrix_sumOfAddPow_zmod_le`, since
  $p \le k$ implies $nk / p \ge 1$ for $n \ge 1$, while $n = 0$ has determinant $1 \neq 0$).

## Source & Attribution

- **Title**: *Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications*
- **Author(s)**: Somphong Jitman and Wannarut Rungrottheera (Department of Mathematics, Faculty of
  Science, Silpakorn University, Nakhon Pathom 73000, Thailand)
- **Copyright**: Copyright © 2026 Somphong Jitman and Wannarut Rungrottheera (retained under the
  source license)
- **Source**: https://arxiv.org/abs/2601.17626 (`arXiv:2601.17626v1`, manuscript dated January 25, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is"
  and "as-available" without representations or warranties of any kind.
- **Modifications / Adaptation & Non-Endorsement Notice**: The Lean 4 modules in
  `Papers/arxiv_2601_17626.lean` and `Papers/arxiv_2601_17626/*.lean`, together with this
  `README.md`, are an AI-generated formalization adapted from the source preprint
  by translating its mathematical definitions, theorem statements, and proofs into Lean 4. No
  endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Scope

All results of `arXiv:2601.17626v1` are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with complete proofs and no omitted sections:

1. **Factorization and rank bounds (Sections 1 & 2.1)**: For a degree-$k$ homogeneous bivariate
   polynomial $p(x, y) = \sum_{i=0}^k \alpha_i x^{k-i} y^i$ and evaluation vectors
   $\mathbf{a}, \mathbf{b} \in R^n$, the $n \times n$ evaluation matrix
   $A_{\mathbf{a}, \mathbf{b}}(p) = [p(a_r, b_s)]_{r,s=1}^n$
   (`Papers.arxiv_2601_17626.evalMatrix`) factors as
   $V_{\mathbf{a}}^{(k)} D_\alpha (W_{\mathbf{b}}^{(k)})^T$, yielding
   $\mathrm{rank}(A_{\mathbf{a}, \mathbf{b}}(p)) \le k + 1$ over any field and
   $\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0$ for $n \ge k + 2$ over any commutative ring.
2. **Borderline square determinants and classical quotient matrices (Section 2.2)**: For
   $n = k + 1$, $\det(A_{\mathbf{a}, \mathbf{b}}(p))$ factors into $(-1)^{\binom{k+1}{2}}$, the
   coefficient product $\prod_{i=0}^k \alpha_i$, and the Vandermonde determinants of $\mathbf{a}$
   and $\mathbf{b}$, yielding explicit closed forms and non-vanishing criteria for $(x + y)^k$,
   $\sum_{i=0}^k x^{k-i} y^i = (x^{k+1} - y^{k+1}) / (x - y)$, and
   $\sum_{i=0}^k (-1)^i x^{k-i} y^i = (x^{k+1} - (-y)^{k+1}) / (x + y)$.
3. **Rectangular regime $n \le k + 1$ via Cauchy–Binet and Jacobi–Trudi determinants (Section
   2.3)**: Combining the Cauchy–Binet expansion over strictly increasing subsets
   $I \subseteq \{0, \dots, k\}$ of cardinality $n$ with the generalized Vandermonde / complete
   homogeneous symmetric polynomial identity expresses $\det(A_{\mathbf{a}, \mathbf{b}}(p))$ as the
   product of the Vandermonde determinants of $\mathbf{a}$ and $\mathbf{b}$ with a sum of paired
   Jacobi–Trudi determinants in $H_m(\mathbf{a})$ and $H_m(\mathbf{b})$, alongside the support-rank
   bound $\mathrm{rank}(A_{\mathbf{a}, \mathbf{b}}(p)) \le \min\{n, \lvert S \rvert\}$.
4. **Sum-form polynomials, $\mathrm{GL}_2$ equivariance, and finite-field probability bounds
   (Section 3)**: For $p(x, y) = f(x + y)$ with $\deg(f) = k$ and $n = k + 1$, reversing the rows
   of the binomial-Hankel core matrix $C_f$ produces a lower-triangular matrix with diagonal
   $\alpha_k \binom{k}{u}$, proving that $\det(A_{\mathbf{a}, \mathbf{b}}(f(x + y)))$ depends only
   on the leading term $\alpha_k t^k$, transforms by $c^{\binom{n}{2}} d^{\binom{n}{2}}$ under
   linear variable changes $B = \begin{psmallmatrix} \alpha & \beta \\ \gamma & \delta
   \end{psmallmatrix} \in \mathrm{GL}_2$ ($c = \alpha + \gamma$, $d = \beta + \delta$), and
   satisfies the Schwartz–Zippel non-vanishing bound $\Pr(\det = 0) \le nk / q$ over finite fields
   $\mathbb{F}_q$ when $\binom{k}{i} \neq 0$ in $\mathbb{F}_q$ for $0 \le i < n$ (and
   unconditionally over prime fields $\mathbb{F}_p$).

## Section-to-Module Mapping

| Paper section | Source labels / items | Lean module |
|:--- |:--- |:--- |
| Section 1 & Section 2.1 | $\widehat{\mathbb{C}}_k[x, y]$, $A_{\mathbf{a}, \mathbf{b}}(p)$, Example 1.1, Eq. (1), Example 2.1, Prop. 2.1 | `Papers/arxiv_2601_17626/Defs.lean` |
| Section 2.2 | Thm. 2.2, Rem. 2.1, Cor. 2.3, Cor. 2.4, Cor. 2.5 | `Papers/arxiv_2601_17626/Borderline.lean` |
| Section 2.3 | Thm. 2.6, Eq. (2), Eq. (3), Prop. 2.7, Thm. 2.8, Cor. 2.9 | `Papers/arxiv_2601_17626/Rectangular.lean` |
| Sections 3.1 & 3.2 | Eq. (4), Prop. 3.1, Cor. 3.2, Rem. 3.1, Prop. 3.3 | `Papers/arxiv_2601_17626/SumForm.lean` |
| Section 3.3 | Lem. 3.4, Prop. 3.5 | `Papers/arxiv_2601_17626/FiniteFields.lean` |
| Paper umbrella | Re-exports all modules above | `Papers/arxiv_2601_17626.lean` |
