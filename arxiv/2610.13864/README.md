# On Divisor Function Polynomials and Dirichlet Series (`arXiv:2610.13864v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt,
*On Divisor Function Polynomials and Dirichlet Series* (`arXiv:2610.13864v1`). All definitions,
theorems, corollaries, remarks, and examples in the compiled preprint (`DIVGEN_AAS.tex`) are
formalized inside `namespace Papers.arxiv_2610_13864` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `megatheorem` axioms or unproved hypotheses.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled source `DIVGEN_AAS.tex` of
Martin N. Huxley, Matthew C. Lettington, and Karl Michael Schmidt, *On Divisor Function Polynomials
and Dirichlet Series* (`arXiv:2610.13864v1`). Each item below is accompanied in
`Papers/arxiv-2610.13864/` by both a verified counterexample to the literal printed wording on the
paper's canonical mathematical carriers and a proof of the amended statement under standard Lean
axioms.

### 1. Non-triviality condition $|A_j| \ge 2$ for $m$-part sum systems (`DIVGEN_AAS.tex`, Section 1, lines 191–199)

- **Compiled text**: Section 1 describes an $m$-part sum system as a tuple of subsets
  $A_1, \dots, A_m \subseteq \mathbb{N}_0$ satisfying $A_1 + \cdots + A_m = \{0, 1, \dots, n - 1\}$
  and $\prod_{j=1}^m |A_j| = n$, and identifies $\mathcal{N}_m(n)$ in Equation `(1.1)` with the
  count of such tuples.
- **Note**: In the cited definition of Lettington and Schmidt (*Integers* **20**:A61, 2020), every
  component set is required to be non-trivial ($|A_j| \ge 2$); without this condition, singleton
  factors $\{0\}$ are permitted and inflate the count for $n \ge 2$. At $(m, n) = (2, 6)$, there are
  $6$ unconstrained $2$-part sum systems (`card_unconstrainedSumSystems_two_six`), whereas Equation
  `(1.1)` and Hylock's formula `(5.1)` give $\mathcal{N}_2(6) = 4$ (`sumSystemCount_two_six`,
  `card_unconstrainedSumSystems_two_six_ne`).
- **Formalization**: Both `IsUnconstrainedSumSystem` and `IsSumSystem` ($|A_j| \ge 2$) are defined
  and characterized in `SumSystems.lean` and `BlockFactorizations.lean`, with `sumSystemCount`
  defined from `sumSystems` so that Equation `(1.1)` (`sumSystemCount_apply_eq_sum_balancedDivisor`)
  and Equation `(5.1)` (`sumSystemCount_apply_eq_sum_nonTrivialDivisor`) hold unconditionally from
  first principles.

### 2. Pole equation and derivative sign in the parenthesis-level partial-sum asymptotic (`DIVGEN_AAS.tex`, Section 3, Remark 3.6, lines 579–585)

- **Compiled text**: For parenthesis level $r \ge 2$, Remark 3.6 writes
  $$\sum_{n=1}^m (P(n, r) + e(n)) \asymp \frac{m^k}{r^2\,k\,\zeta'(k)}$$
  where $k$ satisfies $\zeta(k) = 1 + \frac{1}{k}$, with a parenthetical cross-reference to the
  definition of $r_m$ in Theorem 5.3.
- **Note**: By Equation `(3.5)`, the Dirichlet series
  $D_{P(\cdot, r) + e}(s) = \frac{r + (1 - r)\zeta(s)}{1 + r - r\zeta(s)}$ has its unique real pole
  on $(1, \infty)$ at $\zeta(k_r) = 1 + \frac{1}{r} = \frac{r + 1}{r}$, i.e. $k_r = r_{r + 1}$,
  rather than $\zeta(k) = 1 + \frac{1}{k}$. Furthermore, $\zeta'(k_r) < 0$ on $(1, \infty)$, so the
  positive residue at $s = k_r$ is $-\frac{1}{r^2 \zeta'(k_r)} > 0$. At $r = 8 \ge 2$, the printed
  equation $\zeta(k) = 1 + \frac{1}{k}$ has a root in $(2, 3)$
  (`exists_riemannZeta_eq_one_add_inv_self`) and every root $k > 1$ satisfies $k < 3$
  (`lt_three_of_riemannZeta_eq_one_add_inv_self`), whereas $k_8 = r_9 > 3$
  (`three_lt_parenthesisAbscissa_eight`); consequently the partial sums are not $O(m^k)$ and satisfy
  neither $\Theta$ (`not_isTheta_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`) nor
  $\sim$ (`not_isEquivalent_sum_divisorPolyP_eight_of_riemannZeta_eq_one_add_inv_self`) for the
  printed exponent, while the un-negated denominator is negative for all $r > 0, k > 1$
  (`not_isEquivalent_sum_divisorPolyP_unnegated_re`).
- **Formalization**: Applying the Wiener–Ikehara Tauberian theorem at abscissa $k_r > 1$
  (`ParenthesisAbscissa.lean`, `ParenthesisAsymptotics.lean`) yields the exact limit
  `tendsto_rpow_inv_mul_sum_divisorPolyP_add_one`, asymptotic equivalence
  `isEquivalent_sum_divisorPolyP_add_one_nat` (with $-r^2 k_r \zeta'(k_r)$), and $\Theta$-order
  `isTheta_sum_divisorPolyP_add_one_nat` at $k_r = r_{r + 1}$.

### 3. Point-symmetry centers in Corollary 4.4 (`DIVGEN_AAS.tex`, Section 4, lines 677–686)

- **Compiled text**: Corollary 4.4 proves the centered functional equations
  $P(n, x - \frac{1}{2}) = (-1)^{\omega(n) - 1} P(n, -x - \frac{1}{2})$ and
  $Q(n, x + \frac{1}{2}) = (-1)^{\omega(n) - 1} Q(n, -x + \frac{1}{2})$, and concludes on line 685
  that the zeros of $P(n, \cdot)$ and of $Q(n, \cdot)$ are point-symmetric around $\frac{1}{2}$ and
  $-\frac{1}{2}$, respectively.
- **Note**: Setting $z = -\frac{1}{2} + x$ in the first identity reflects $z \mapsto -1 - z =
  2(-\frac{1}{2}) - z$ around $-\frac{1}{2}$, while setting $z = \frac{1}{2} + x$ in the second
  identity reflects $z \mapsto 1 - z = 2(\frac{1}{2}) - z$ around $\frac{1}{2}$; thus the two
  centers in line 685 are transposed. For the squarefree integer $n = 6$, $P(6, -\frac{1}{2}) = 0$
  whereas $P(6, \frac{3}{2}) = 4 \neq 0$ (`not_divisorPolyP_six_pointSymmetric_pos_half`), and
  $Q(6, \frac{1}{2}) = 0$ whereas $Q(6, -\frac{3}{2}) = -4 \neq 0$
  (`not_divisorPolyQ_six_pointSymmetric_neg_half`).
- **Formalization**: Both functional equations and the repaired root symmetries around $-\frac{1}{2}$
  (`divisorPolyP_neg_half_add_eq_zero_iff_of_squarefree`) and $\frac{1}{2}$
  (`divisorPolyQ_half_add_eq_zero_iff_of_squarefree`) are proved in
  `SquarefreeDivisorPolynomials.lean`.

### 4. Primorial index in Example 4.5 (`DIVGEN_AAS.tex`, Section 4, lines 689–698)

- **Compiled text**: Example 4.5 states that the roots of $P(210, \cdot)$ and $Q(210, \cdot)$
  ($210 = 2 \cdot 3 \cdot 5 \cdot 7$) are the four nested-radical values
  $-\frac{1}{2} \pm \frac{1}{2}\sqrt{\frac{1}{2} \pm \frac{1}{2}\sqrt{\frac{7}{15}}}$ and
  $\frac{1}{2} \pm \frac{1}{2}\sqrt{\frac{1}{2} \pm \frac{1}{2}\sqrt{\frac{7}{15}}}$, respectively.
- **Note**: Because $\omega(210) = 4$, $P(210, x) = f_4(x) = 1 + 6x + 12x^2 + 6x^3$ and
  $Q(210, x) = f_4(x - 1)$ have degree $3$, with exact root sets
  $\{-\frac{1}{2}, -\frac{1}{2} \pm \frac{1}{\sqrt{6}}\}$ (`divisorPolyP_210_eq_zero_iff`) and
  $\{\frac{1}{2}, \frac{1}{2} \pm \frac{1}{\sqrt{6}}\}$ (`divisorPolyQ_210_eq_zero_iff`), and are
  non-zero on all four printed nested-radical values
  (`divisorPolyP_210_ne_zero_of_mem_fubiniFiveRootSetP`,
  `divisorPolyQ_210_ne_zero_of_mem_fubiniFiveRootSetQ`). The four printed nested-radical values are
  the exact roots of $f_5(x)$ and $f_5(x - 1)$, i.e. of $P(n, \cdot)$ and $Q(n, \cdot)$ for
  squarefree integers with $\omega(n) = 5$ such as $n = 2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$
  (`divisorPolyP_2310_eq_zero_iff`, `divisorPolyQ_2310_eq_zero_iff`).
- **Formalization**: Both the $\omega = 4$ ($n = 210$) and $\omega = 5$ ($n = 2310$) root sets are
  proved in `OrderedBellBernoulli.lean` and `SquarefreeBernoulliZeta.lean`.

### 5. Sixth decimal digit of $r_2$ in Theorem 5.3 (`DIVGEN_AAS.tex`, Section 5, line 856)

- **Compiled text**: Theorem 5.3 records the illustrative decimal value
  $r_2 \approx 1.728649\dots$ for the unique real root $r_2 > 1$ of $\zeta(r_2) = 2$.
- **Note**: Rigorous Euler–Maclaurin bounds show $1.728647 < r_2 < 1.728648$
  (`sumSystemAbscissa_two_gt`, `sumSystemAbscissa_two_lt`), so $r_2 < 1.728649$
  (`sumSystemAbscissa_two_lt_paper_approx`) with $|r_2 - 1.728649| < 3 \times 10^{-6}$
  (`abs_sumSystemAbscissa_two_sub_lt`).
- **Formalization**: Proved in `AbscissaEnclosure.lean`.

### 6. Complex half-plane convergence of the alternative balanced series in Remark 5.5 (`DIVGEN_AAS.tex`, Section 5, lines 946–960)

- **Compiled text**: Remark 5.5 states that the alternative expansion
  $$\sum_{n=1}^\infty \frac{\mathcal{N}_m(n)}{n^s} =
    \sum_{L=1}^\infty m!\,S(L, m)\left(1 - \frac{1}{\zeta(s)}\right)^L$$
  is absolutely convergent for $\mathrm{Re}(s) > r_m$, and writes the majorant summability criterion
  on line 959 as $\frac{\zeta(s)}{\zeta(2s)} < \frac{m + 1}{m}$.
- **Note**: Since $m!\,S(L, m)$ grows asymptotically like $m^L$, the outer Stirling power series
  $\sum_{L=1}^\infty m!\,S(L, m)\,w^L$ converges if and only if $|w| < \frac{1}{m}$
  (`summable_stirlingSecond_mul_pow_iff`). Along the real ray $s = r > r_m$, monotonicity of
  $\zeta$ guarantees $0 < 1 - \frac{1}{\zeta(r)} < \frac{1}{m}$; however, on vertical lines inside
  the complex half-plane $\mathrm{Re}(s) > r_m$, $1/\zeta(\sigma + i t) = \sum_n \mu(n) n^{-\sigma - i t}$
  oscillates. At $m = 2$, $\mathrm{Re}(2 + i t) = 2 > 1.728648 > r_2$, yet a Bohr-polynomial
  mean-value calculation shows that there exists $t \in \mathbb{R}$ with
  $\lVert 1 - 1/\zeta(2 + i t) \rVert > \frac{1}{2}$, where the $m = 2$ alternative series diverges
  (`exists_re_eq_two_not_summable_altSeries`,
  `exists_re_gt_sumSystemAbscissa_two_not_summable_altSeries`). Likewise, the real majorant of lines
  953–956 is summable if and only if
  $\frac{\mathrm{Re}\,\zeta(\mathrm{Re}(s))}{\mathrm{Re}\,\zeta(2\,\mathrm{Re}(s))} < \frac{m + 1}{m}$.
- **Formalization**: The exact disk $|w| < 1/m$, repaired complex identity on
  $\{\mathrm{Re}(s) > r_m\} \cap \{\lVert 1 - 1/\zeta(s) \rVert < 1/m\}$, unconditional real-ray
  convergence for $r > r_m$, and exact real majorant criterion are proved in
  `BalancedDirichletSeries.lean`, and the vertical-line divergence witness at $\mathrm{Re}(s) = 2$
  is proved in `BohrMeanDivergence.lean`.

## Source & Attribution

- **Title**: *On Divisor Function Polynomials and Dirichlet Series*
- **Author(s)**: Martin N. Huxley, Matthew C. Lettington, Karl Michael Schmidt
- **Copyright**: Copyright © 2026 Martin N. Huxley, Matthew C. Lettington, Karl Michael Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13864 (`arXiv:2610.13864v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every definition, theorem, corollary, remark, and example in Sections 1–5 of `arXiv:2610.13864v1`
is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ArithmeticFunction`,
`Polynomial ℤ`, `LSeries`, `riemannZeta`, `Nat.stirlingSecond`, `bernoulli`, `bernoulli'`, and
pointwise `Finset ℕ` Minkowski sums) and proved strictly under standard Lean axioms:

- **Section 1 & Combinatorial Foundations**: Minkowski sum systems (`IsSumSystem` and
  `IsUnconstrainedSumSystem`), the two-set Vaidya–Long–de Bruijn block-division theorem, iterated
  block factorizations, inclusion–exclusion enumeration of adjacent-distinct surjections, Hylock's
  formula $\mathcal{N}_m(n) = \sum_{L=1}^{\Omega(n)} m!\,S(L - 1, m - 1)\,c_L(n)$, and Equation
  `(1.1)` $\mathcal{N}_m(n) = \sum_{L=1}^{\Omega(n)} m!\,S(L, m)\,c_L^{(-L)}(n)$.
- **Section 2**: $j$-fold Dirichlet convolution over ordered factorizations,
  convolution units, the divisor function hierarchy ($d_j$, $c_j$, $c_j^{(r)}$, $c_j^{(-j)}$, and
  $b_j = |c_j^{(-j)}|$), Theorem 2.2 ($b_j = (|\mu| - e)^{*j}$ and
  $L(b_j, s) = (\zeta(s)/\zeta(2s) - 1)^j$), and Remark 2.3
  ($L(c_j^{(-j)}, s) = (1 - 1/\zeta(s))^j$).
- **Section 3**: Divisor function polynomials $P(n, x)$ and $Q(n, x)$
  (Definition 3.1), Taylor coefficient extraction (Remark 3.2), the unitary shift
  $P(n, x - 1) = Q(n, x)$ via negative-binomial convolution (Theorem 3.3), complex Dirichlet series
  and rational analytic continuations $D_P, D_Q, D_{P + e}, D_{Q + e}$ with factorization identities
  (Theorem 3.4), sum-over-proper-divisor recurrences (Theorem 3.5), combinatorial specializations at
  $x \in \{-2, -1, 0, 1\}$, parenthesis-level recurrences, and Wiener–Ikehara partial-sum
  asymptotics (Remark 3.6).
- **Section 4**: Bernoulli exponential generating functions and standard/signed
  ordered Bell polynomials $F_n(x), F_n^-(x)$ (Definition 4.1), squarefree specialization
  $x P(n, x) = F_{\omega(n)}(x)$ and $x Q(n, x) = F_{\omega(n)}^-(x)$ (Theorem 4.2), squarefree
  sum-system counts (Remark 4.3), Tanny–Kellner reciprocity and centered root point-symmetry
  (Corollary 4.4), explicit root sets at $n = 210$ and $n = 2310$ (Example 4.5), Bernoulli divisor
  sums and interval integrals (Theorem 4.6, Remark 4.7), and even zeta values $\zeta(2t)$
  (Corollary 4.8).
- **Section 5**: Pointwise Stirling sum equivalence (Theorem 5.1, Remark 5.2),
  Dirichlet series $L(\mathcal{N}_m, s) = \sum_{L=1}^\infty m!\,S(L - 1, m - 1)\,(\zeta(s) - 1)^L$
  on $\mathrm{Re}(s) > r_m$ with unique abscissa $\zeta(r_m) = m/(m - 1)$, six-digit enclosure
  $1.728647 < r_2 < 1.728648$, logarithmic bounds $r_m = \Theta(\log m)$ (Theorem 5.3), partial
  summation for $\zeta(s)$ (Remark 5.4), and exact convergence analysis plus vertical-line Bohr
  oscillation witness for the alternative balanced Stirling series (Remark 5.5).

Minor statement discrepancies in `arXiv:2610.13864v1` (such as the omitted $|A_j| \ge 2$ condition
in Section 1 prose, the printed exponent equation $\zeta(k) = 1 + 1/k$ in Remark 3.6, transposed
symmetry centers in Corollary 4.4, $\omega = 5$ vs. $\omega = 4$ roots in Example 4.5, the sixth
decimal place of $r_2$, and vertical-line oscillation in Remark 5.5) are documented with both
counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2610.13864.lean` | Top-level umbrella exporting the formalization |
| `Papers/arxiv-2610.13864/DivisorFunctions.lean` | Section 2: $j$-fold convolution, $d_j, c_j, c_j^{(r)}, c_j^{(-j)}, b_j$, Theorem 2.2, Remark 2.3; Section 4: Eq. `(4.1)` |
| `Papers/arxiv-2610.13864/DivisorPolynomials.lean` | Section 3: Definition 3.1 ($P, Q$), Remark 3.2, and Theorem 3.3 ($P(n, x - 1) = Q(n, x)$) |
| `Papers/arxiv-2610.13864/DivisorPolySeries.lean` | Section 3: Theorem 3.4 Dirichlet series, rational continuations, and product identities |
| `Papers/arxiv-2610.13864/DivisorPolyRecurrences.lean` | Section 3: Theorem 3.5 proper-divisor recurrences and Remark 3.6 specializations |
| `Papers/arxiv-2610.13864/ParenthesisAbscissa.lean` | Section 3: real $\zeta'$ negativity, vertical-line non-attainment, and parenthesis abscissa $k_r = r_{r + 1}$ |
| `Papers/arxiv-2610.13864/ParenthesisAsymptotics.lean` | Section 3: Remark 3.6 Wiener–Ikehara partial-sum asymptotic and $r = 8$ discrepancy counterexample |
| `Papers/arxiv-2610.13864/OrderedBellPolynomials.lean` | Section 4: Definition 4.1 Bernoulli series, ordered Bell polynomials, and Tanny–Kellner reciprocity |
| `Papers/arxiv-2610.13864/OrderedBellBernoulli.lean` | Section 4: cubic/quartic ordered Bell root sets ($f_4, f_5$), Kellner's Bernoulli–Stirling identity, and integrals |
| `Papers/arxiv-2610.13864/SquarefreeDivisorPolynomials.lean` | Section 4: Theorem 4.2, Remark 4.3, Corollary 4.4, and $n = 6$ swapped-center counterexample |
| `Papers/arxiv-2610.13864/SquarefreeBernoulliZeta.lean` | Section 4: Example 4.5 ($n = 210, 2310$), Theorem 4.6, Remark 4.7, and Corollary 4.8 |
| `Papers/arxiv-2610.13864/SumSystems.lean` | Section 1: Minkowski sum systems and two-set Vaidya–Long–de Bruijn block division |
| `Papers/arxiv-2610.13864/BlockFactorizations.lean` | Section 1: iterated block factorizations and adjacent-distinct map decompositions |
| `Papers/arxiv-2610.13864/SumSystemCounting.lean` | Section 1 & Remark 5.2: adjacent surjection counts, Hylock's formula, and $(2, 6)$ comparison |
| `Papers/arxiv-2610.13864/SumSystemAbscissa.lean` | Equation `(1.1)`, Theorem 5.1, Remark 5.2, real $\zeta$ monotonicity, and $r_m = \Theta(\log m)$ |
| `Papers/arxiv-2610.13864/AbscissaEnclosure.lean` | Section 5: Euler–Maclaurin six-digit enclosure $1.728647 < r_2 < 1.728648$ |
| `Papers/arxiv-2610.13864/SumSystemDirichletSeries.lean` | Section 5: Theorem 5.3 complex Dirichlet series of $\mathcal{N}_m$ and Remark 5.4 integral formula |
| `Papers/arxiv-2610.13864/BalancedDirichletSeries.lean` | Section 5: Remark 5.5 radius $|w| < 1/m$, repaired balanced series, real ray, and majorant criterion |
| `Papers/arxiv-2610.13864/BohrMeanDivergence.lean` | Section 5: Remark 5.5 Bohr mean-value divergence witness on $\mathrm{Re}(s) = 2 > r_2$ |
