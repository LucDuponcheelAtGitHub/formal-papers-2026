# Formalization of `arXiv:2606.01037v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A further study of polynomial $g_{n,q}$ over finite fields*
- **Author(s)**: Neranga Fernando, Bhitali Kousik
- **Copyright**: Copyright © 2026 Neranga Fernando, Bhitali Kousik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01037 (`arXiv:2606.01037v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, propositions, lemmas, theorems, corollaries,
examples, remarks, open-question algebraic reductions, and conjecture equivalences in
`draftMay31.tex` (`arXiv:2606.01037v1`). Every proof is verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms
and no `sorry`s.

- **Open conjecture (Conjecture 5.23)**: Stated cleanly via the canonical open-conjecture predicate
  `FiniteField.DiagonalPowerSumPermConjecture` (`PaperLib.FieldTheory.Finite.AdmissibleDiagonal`)
  and proved equivalent to it in
  `Papers.arxiv_2606_01037.diagonalPowerSumPermConjecture_iff_diagHouPoly` (together with the
  pointwise Remark 5.24 reduction
  `Papers.arxiv_2606_01037.isPermutation_diagHouPoly_iff_of_diagPowerSum_imp`).
- **Open questions (Section 6, Questions 6.1–6.8)**: All eight polynomial and finite-field trace
  reduction identities asserted in Questions 6.1–6.8 are proved unconditionally, together with
  `IsDesirable` equivalences and concrete base-$4$ specializations from the Appendix table.
- **Verified formalization notes**: Five minor compiled-source discrepancies (Lemma 2.6(6), Lemma 2.9,
  Lemma 5.12, Lemma 5.16, and Proposition 5.20) are documented with formal counterexamples and
  repaired theorems in [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 5.23
  (`FiniteField.DiagonalPowerSumPermConjecture`, in
  `PaperLib.FieldTheory.Finite.AdmissibleDiagonal`) is formalized as an explicit `Prop`
  hypothesis in `Papers.arxiv_2606_01037.isPermutation_diagHouPoly_iff_of_conjecture` and proved
  equivalent to the target characterization in
  `Papers.arxiv_2606_01037.diagonalPowerSumPermConjecture_iff_diagHouPoly` (with the pointwise
  Remark 5.24 reduction in `Papers.arxiv_2606_01037.isPermutation_diagHouPoly_iff_of_diagPowerSum_imp`).

## Module Map

### Paper Modules (`Papers/arxiv_2606_01037/`)

- [`Papers/arxiv_2606_01037.lean`](Papers/arxiv_2606_01037/): Top-level umbrella re-exporting all
  six paper modules.
- [`Defs.lean`](Papers/arxiv_2606_01037/Defs.lean): Section 1 & Proposition 2.1 — univariate Hou polynomial `houPoly`,
  integer Waring expansion `waringHouPolyInt` (Eq. 1.2), defining functional equation and
  uniqueness (Eq. 1.1), desirable triples `IsDesirable`, partial trace polynomial `traceSumPoly`
  ($S_k$), and $q$-power shift identities.
- [`Identities.lean`](Papers/arxiv_2606_01037/Identities.lean): Section 2 — base-$q$ low-weight identities, Theorem 2.2,
  Lemmas 2.3–2.9, general two-term binomial formula
  `houPoly_sub_mul_pow_add_sub_mul_pow`, and formal counterexamples/repairs for Lemma 2.6(6) and
  Lemma 2.9.
- [`EvenCharPerm.lean`](Papers/arxiv_2606_01037/EvenCharPerm.lean): Section 3 — Proposition 3.1 (Fernando–Hou trace-fiber
  criterion), Theorems 3.2 and 3.4 (two infinite families of desirable triples over
  $\mathbb{F}_{4^e}$), Examples 3.3 and 3.5 on `GaloisField 2 12` ($n = 135209, 137249$), and
  Proposition 3.6 with the $e = 5$ permutation theorem on `GaloisField 2 10` ($n = 4289$).
- [`Multivariate.lean`](Papers/arxiv_2606_01037/Multivariate.lean): Section 4 — elementary symmetric shift formula Eq.
  (4.1), multivariate Hou polynomial `mvHouPoly`, integer Waring lift `mvWaringHouPolyInt`,
  functional equations, Remark 4.1, Propositions 4.2–4.3 (recurrences), Propositions 4.4–4.5
  (`PowerSeries` generating functions), and Lemmas 4.6–4.9 (base-$q$ weight and $q^i$-shifts).
- [`MultivariatePerm.lean`](Papers/arxiv_2606_01037/MultivariatePerm.lean): Section 5 — Theorems 5.1–5.3 and Lemma 5.4
  (multivariate PP/LPP background), Propositions 5.5–5.6, Corollary 5.7, Theorem 5.8 (`List.TFAE`
  for $f \circ h$), `diagHouPoly` ($g_{n,q}^{(\ell)}$), Theorems 5.9 and 5.11, Lemmas 5.12, 5.16,
  and 5.17, Propositions 5.14, 5.18, and 5.20, Remarks 5.10, 5.13, 5.19, 5.22, and 5.24, Theorem
  5.21, Conjecture 5.23, and formal counterexamples/repairs for Lemma 5.12, Lemma 5.16, and
  Proposition 5.20.
- [`OpenQuestions.lean`](Papers/arxiv_2606_01037/OpenQuestions.lean): Section 6 & Appendix — exact polynomial and
  finite-field trace reductions for Questions 6.1–6.8, desirable-triple reformulations, and
  concrete base-$4$ specializations on `GaloisField`.

### Supporting Reusable `PaperLib` Leaves

- `PaperLib.FieldTheory.Finite.MultivariatePerm`: `MvPolynomial.IsPermutation`,
  `MvPolynomial.slicePoly`, `MvPolynomial.IsLocalPermutation`, composition invariance, direct-sum
  LPP characterization, and the Lidl–Niederreiter prime-field direct-sum theorem.
- `PaperLib.FieldTheory.Finite.LocalPermDegree`: reduced multivariate vanishing and degree
  bounds for local permutation polynomials over finite fields.
- `PaperLib.FieldTheory.Finite.LinearizedFiber`: $q$-associates and the Fernando–Hou
  $r^m$-linearized fiber permutation criterion over finite-field towers.
- `PaperLib.FieldTheory.Finite.DiagonalPowerSum`: `Nat.IsPAdmissible`,
  `MvPolynomial.diagPowerSum`, Jacobi-sum fiber counts, exponent GCD reduction, quadratic ($d = 2$)
  and bivariate ($k = 2$) criteria, and $M_k(d)$ parity formulas.
- `PaperLib.FieldTheory.Finite.AdmissibleGaussSum`: Gauss-sum evaluation for $(p, r)$-admissible
  exponents via Davenport–Hasse, Coelho's unit diagonal zero-locus formula, and Dirichlet
  $L(1, \psi)$ evaluation for odd primitive characters.
- `PaperLib.FieldTheory.Finite.AdmissibleDiagonal`: Stickelberger valuation rigidity, Oliveira's
  maximal Weil bound characterization, exact $(k, d) = (4, 3)$ fiber count, $(p, r)$-admissible
  non-permutation theorems, and `FiniteField.DiagonalPowerSumPermConjecture`.

## Formalization Notes

This document records verified mathematical discrepancies between the compiled LaTeX source
`draftMay31.tex` (`arXiv:2606.01037v1`, Neranga Fernando and Bhitali
Kousik, *A further study of polynomial $g_{n,q}$ over finite fields*) and what holds mathematically
under all standing hypotheses. Every discrepancy below is minor and locally repairable; each entry
is accompanied by a formally proved counterexample under standard Lean axioms and a formally proved
repaired statement used for all downstream results.

### 1. Lemma 2.6(6) (`draftMay31.tex:207`)

- **Compiled statement**: Item (6) repeats the index $(q - 3) q^a + (q - 2) q^b$ from item (5) on
  the left-hand side while asserting $g_{(q-3)q^a + (q-2)q^b} = 3 (S_b - S_a)^{q - 4}$.
- **Counterexample**: Over $\mathbb{F}_5$ ($q = 5$, $a = 0$, $b = 1$), the duplicated index gives
  $g_{17, 5}(X) = -3 X \neq 3 X$ at $X = 1$. Formalized in
  `Papers.arxiv_2606_01037.houPoly_lem_2_6_item_6_counterexample_zmod_five`.
- **Repair**: The intended index is the swapped pair $(q - 2) q^a + (q - 3) q^b$, which satisfies
  $g_{(q-2)q^a + (q-3)q^b, q} = 3 (S_b - S_a)^{q - 4}$ for $q = p^m \ge 4$. Formalized in
  `Papers.arxiv_2606_01037.houPoly_sub_two_mul_pow_add_sub_three_mul_pow` (a special case of the
  general binomial formula `Papers.arxiv_2606_01037.houPoly_sub_mul_pow_add_sub_mul_pow`).

### 2. Lemma 2.9 (`draftMay31.tex:253`)

- **Compiled statement**: For $n = (q - 3) q^0 + (q - 3) q^1 + 4 q^2$, the statement writes
  $g_{n, q} = -1 + 6 S_2^2 S_1^{q - 5} (S_2^2 + 2 S_2 S_1 - S_1^2)$, with $+S_2^2$ inside the
  parentheses, whereas line 284 of its own proof derives $-S_2^2 + 2 S_2 S_1 - S_1^2$.
- **Counterexample**: Over $\mathbb{F}_5$ ($q = 5$, $n = 112$), evaluating at $X = 1$ refutes the
  $+S_2^2$ sign. Formalized in
  `Papers.arxiv_2606_01037.houPoly_lem_2_9_counterexample_zmod_five`.
- **Repair**: The correct identity is
  $g_{(q-3)+(q-3)q+4q^2, q} = -1 + 6 S_2^2 S_1^{q-5} (-S_2^2 + 2 S_2 S_1 - S_1^2)$ for
  $q = p^m \ge 5$ (`Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_four_mul_sq`,
  together with its expanded form
  `Papers.arxiv_2606_01037.houPoly_sub_three_add_sub_three_mul_add_four_mul_sq_expanded`).

### 3. Lemma 5.12 (`draftMay31.tex:736-738`)

- **Compiled statement**: For $b \in \mathbb{F}_Q$, the solution count $N$ of
  $\sigma_\ell(X_1, \dots, X_k) = b$ in $\mathbb{F}_Q^k$ is printed with $J_0$ instead of $J_b$
  in the Jacobi sum and with character order $d = \gcd(k, Q - 1)$ instead of $d = \gcd(\ell, Q - 1)$
  (and $\mathbb{F}_Q^n$ for $\mathbb{F}_Q^k$).
- **Counterexample**: Over $\mathbb{F}_3$ (`ZMod 3`),
  - for $k = 1$, $\ell = 2$, $b = 1$, using $d = \gcd(k, Q - 1) = 1$ yields $3^0 = 1$, whereas
    $x_0^2 = 1$ has $2$ solutions;
  - for $k = 2$, $\ell = 2$, $b = 1$ (where $\gcd(k, Q - 1) = \gcd(\ell, Q - 1) = 2$), using $J_0$
    yields the $b = 0$ count $1$, whereas $x_0^2 + x_1^2 = 1$ has $4$ solutions.
  Formalized in `Papers.arxiv_2606_01037.lem_5_12_literal_counterexample_zmod_three`.
- **Repair**: With $d = \gcd(\ell, Q - 1)$ and $J_b(\lambda_1^{i_1}, \dots, \lambda_k^{i_k})$,
  the exact fiber count holds for all $k, \ell > 0$ and $b \in \mathbb{F}_Q$
  (`Papers.arxiv_2606_01037.diagonalPointCount_diagPowerSum_eq_jacobiSum`).

### 4. Lemma 5.16 (`draftMay31.tex:775`)

- **Compiled statement**: The concluding clause states unconditionally that for $k = 2$, the number
  of solutions $N$ of $x_1^d + x_2^d = 0$ in $\mathbb{F}_Q^2$ is $N = Q + (Q - 1)(d - 1)$.
- **Counterexample**: Over $\mathbb{F}_5$ (`ZMod 5`) with $d = 4 \mid 5 - 1$, $x_0^4 + x_1^4 = 0$
  has only $N = 1$ solution (since $x^4 = 1$ for every $x \in \mathbb{F}_5^\times$ and $1 + 1 \neq 0$),
  not $5 + 4 \cdot 3 = 17$. Formalized in
  `Papers.arxiv_2606_01037.lem_5_16_fin_two_counterexample_zmod_five`.
- **Repair**: For $0 < d$ and $d \mid Q - 1$,
  $N(x_0^d + x_1^d = 0) = Q + (Q - 1)(d - 1)$ if $(-1)^{(Q - 1)/d} = 1$, and $N = 1$ otherwise
  (`Papers.arxiv_2606_01037.diagonalPointCount_fin_two_zero_repaired`). In both cases $N \neq Q$
  whenever $d > 1$, so Proposition 5.18 remains valid and is proved in full
  generality (`Papers.arxiv_2606_01037.isPermutation_diagPowerSum_fin_two_iff_paper`).

### 5. Proposition 5.20 (`draftMay31.tex:817-819`)

- **Compiled statement**: The statement assumes $Q = p^s$ with $s$ even and
  $d = \gcd(\ell, Q - 1)$ $(p, r)$-admissible, omitting the condition $d > 1$ (or $d > 2$, which is
  invoked on line 823 of its proof). In addition, Case II of the proof (`draftMay31.tex:848-858`)
  writes $N = N^*(\sigma_d) + 1$ for $(k, d) = (4, 3)$, overlooking the partial-zero solutions with
  $2$ or $3$ nonzero coordinates.
- **Counterexample**: Over $\mathbb{F}_4$ (`GaloisField 2 2`, $Q = 2^2$, even exponent $s = 2$),
  taking $k = 3$ and $\ell = 1$ gives $d = \gcd(1, 3) = 1$, which is $(2, 1)$-admissible under
  Definition 5.15 ($1 \mid 2^1 + 1$), yet $\sigma_1(X_0, X_1, X_2) = X_0 + X_1 + X_2$ is a
  permutation polynomial over $\mathbb{F}_4$. Formalized in
  `Papers.arxiv_2606_01037.prop_5_20_omitted_d_gt_one_counterexample_galoisField_four`.
- **Repair**: Adding $d > 1$ restores the proposition for all $k > 2$
  (`Papers.arxiv_2606_01037.not_isPermutation_diagPowerSum_of_isPAdmissible_paper`), including a
  complete proof of the $(k, d) = (4, 3)$ case via the exact full count
  $N(\sigma_3 = 0) = Q^3 + 6 Q (Q - 1)$ summing over all coordinate supports
  (`Papers.arxiv_2606_01037.diagonalPointCount_fin_four_three_zero_paper`).
