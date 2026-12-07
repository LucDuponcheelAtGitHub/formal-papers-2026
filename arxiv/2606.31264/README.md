# Formalization of *Some new congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and analogues* (`arXiv:2606.31264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement-level discrepancies identified while formalizing Gaurab
Bardhan and Nipen Saikia, *"Some new congruences and identities for $SOME(n)$, $DSOME(n)$,
$\overline{SOME}(n)$ functions and analogues"* (`arXiv:2606.31264`, version `arXiv:2606.31264v1`,
submitted 2026-06-30; compiled source `Nsome.tex`). For each item,
both a Lean 4 counterexample to the literal printed wording on the paper's canonical partition
carriers and the intended amended theorem are proved in `namespace Papers.arxiv_2606_31264`.

---

### 1. Theorem 3.7 (`Nsome.tex`, lines 559–572, `arXiv:2606.31264v1`) — Bilateral Pentagonal Summation Range

- **Compiled source statement**: Theorem 3.7 (`Nsome.tex`, lines 559–572) states that for every
  integer $n \ge 1$,
  $$
  \overline{\mathrm{SOME}}(n)
    = \mathrm{SOME}(n) + \mathrm{DSOME}(n)
      + \sum_{\substack{r = 1 \\ r \ne 0}}^{\infty} (-1)^{r + 1}
          \overline{\mathrm{SOME}}\!\left(n - \frac{r(3r - 1)}{2}\right)
      + \sum_{\substack{r = 1 \\ r \ne 0}}^{\infty} (-1)^r
          \mathrm{SOME}\bigl(n - r(3r - 1)\bigr).
  $$
- **Mathematical analysis**: In the proof (`Nsome.tex`, lines 606–611), the generating-function
  identity
  $$
  (q; q)_\infty \sum_{n = 1}^{\infty} \overline{\mathrm{SOME}}(n) q^n
    = (q^2; q^2)_\infty \sum_{n = 0}^{\infty} \mathrm{SOME}(n) q^n
      + \sum_{n = 1}^{\infty} \mathrm{DSOME}(n) q^n
  $$
  (Eq. (3.28)) is expanded via Euler's pentagonal number theorem (Eq. (2.3), line 199),
  $$
  (q; q)_\infty = 1 + \sum_{\substack{r = -\infty \\ r \ne 0}}^{\infty} (-1)^r q^{r(3r - 1)/2}.
  $$
  In Theorem 3.7, the lower summation limit was transcribed as $r = 1$ (leaving the redundant side
  condition $r \ne 0$ intact) rather than $r = -\infty$. Because generalized pentagonal numbers
  $r(3r - 1)/2$ take distinct positive values at negative integers (for instance, $r = -1$ gives
  $(-1)(-4)/2 = 2$), restricting to $r \ge 1$ omits the negative-$r$ summands.
- **Concrete counterexample ($n = 3$)**: For $n = 3 \ge 1$, we have $\mathrm{SOME}(3) = 5$,
  $\mathrm{DSOME}(3) = 2$, $\overline{\mathrm{SOME}}(1) = 2$, $\overline{\mathrm{SOME}}(2) = 0$,
  and $\overline{\mathrm{SOME}}(3) = 8$. Restricting both sums to $r \ge 1$ retains only $r = 1$
  ($r(3r - 1)/2 = 1$ and $r(3r - 1) = 2$), giving
  $$
  \mathrm{SOME}(3) + \mathrm{DSOME}(3) + (-1)^2 \overline{\mathrm{SOME}}(2)
    + (-1)^1 \mathrm{SOME}(1)
    = 5 + 2 + 0 - 1 = 6 \ne 8 = \overline{\mathrm{SOME}}(3).
  $$
  Including $r = -1$ in the first sum contributes $(-1)^0 \overline{\mathrm{SOME}}(3 - 2) = 2$,
  restoring $6 + 2 = 8$.
- **Lean declarations (`Papers/arxiv_2606_31264/Congruences.lean`)**:
  - Counterexample to the $r \ge 1$ restriction: `overpartitionSome_three_ne_pos_pentagonal_sum`.
  - Repaired bilateral identities over $r \in \mathbb{Z} \setminus \{0\}$:
    `overpartitionSome_eq_some_add_dsome_add_finsum` and
    `overpartitionSome_eq_some_add_dsome_add_sum_Icc`.

---

### 2. Corollary 3.9 (`Nsome.tex`, lines 693–694, `arXiv:2606.31264v1`) — Quantifier Scope in Step-`1` Non-Monotonicity of `SOME`

- **Compiled source statement**: Immediately after proving $\mathrm{SOME}(n) \ge
  \mathrm{SOME}(n - 2)$ for all $n \ge 2$ (Theorem 3.8), Corollary 3.9 states:
  *"For any integer $n$, $SOME(n+1) \ngeq SOME(n)$."*
- **Mathematical analysis**: In natural-language mathematical English, *"for any $n$,
  $\mathrm{SOME}(n + 1) \ngeq \mathrm{SOME}(n)$"* is written here to express that step-$1$
  monotonicity does **not** hold universally across all positive integers $n$
  ($\neg \forall n \ge 1,\; \mathrm{SOME}(n + 1) \ge \mathrm{SOME}(n)$), contrasting with the
  step-$2$ monotonicity of Theorem 3.8 and the parity-subsequence monotonicity of Corollary 3.10.
  If read literally with the universal quantifier scoping outside the negated inequality
  ($\forall n \ge 1,\; \neg (\mathrm{SOME}(n + 1) \ge \mathrm{SOME}(n))$), the statement fails at
  $n = 2$, since $\mathrm{SOME}(2) = 0 \le 5 = \mathrm{SOME}(3)$. Conversely, at $n = 1$,
  $\mathrm{SOME}(2) = 0 < 1 = \mathrm{SOME}(1)$, confirming that universal step-$1$ monotonicity
  fails.
- **Lean declarations (`Papers/arxiv_2606_31264/Monotonicity.lean`)**:
  - Disproof of the literal $\forall \neg$ reading (witnessed at $n = 2$):
    `not_forall_pos_not_some_le_succ`.
  - Repaired $\neg \forall$ / $\exists$ non-monotonicity statements (witnessed at $n = 1$):
    `not_forall_pos_some_le_succ` and `exists_pos_some_succ_lt`.

---

### 3. Corollary 3.13 (`Nsome.tex`, lines 788–789, `arXiv:2606.31264v1`) — Quantifier Scope in Step-`1` Non-Monotonicity of `\overline{SOME}`

- **Compiled source statement**: Immediately after proving $\overline{\mathrm{SOME}}(n) \ge
  \overline{\mathrm{SOME}}(n - 2)$ for all $n \ge 2$ (Theorem 3.12), Corollary 3.13 states:
  *"For any integer $n$, $\overline{SOME}(n+1) \ngeq \overline{SOME}(n)$."*
- **Mathematical analysis**: Exactly as in Corollary 3.9, this expresses the failure of universal
  step-$1$ monotonicity ($\neg \forall n \ge 1,\; \overline{\mathrm{SOME}}(n + 1) \ge
  \overline{\mathrm{SOME}}(n)$). The literal $\forall \neg$ reading fails at $n = 2$ because
  $\overline{\mathrm{SOME}}(2) = 0 \le 8 = \overline{\mathrm{SOME}}(3)$, while universal step-$1$
  monotonicity indeed fails at $n = 1$ because $\overline{\mathrm{SOME}}(2) = 0 < 2 =
  \overline{\mathrm{SOME}}(1)$.
- **Lean declarations (`Papers/arxiv_2606_31264/Monotonicity.lean`)**:
  - Disproof of the literal $\forall \neg$ reading (witnessed at $n = 2$):
    `not_forall_pos_not_overpartitionSome_le_succ`.
  - Repaired $\neg \forall$ / $\exists$ non-monotonicity statements (witnessed at $n = 1$):
    `not_forall_pos_overpartitionSome_le_succ` and `exists_pos_overpartitionSome_succ_lt`.

## Source & Attribution

- **Title**: *Some new congruences and identities for $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ functions and analogues*
- **Author(s)**: Gaurab Bardhan, Nipen Saikia
- **Copyright**: Copyright © 2026 Gaurab Bardhan, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31264 (`arXiv:2606.31264`, version `arXiv:2606.31264v1`, submitted 2026-06-30); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2606.31264v1`
(`Nsome.tex`, Sections 1–5, lines 1–1190) in Lean with standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axioms, megatheorems, or open
conjectures are assumed, and no sections of the preprint are omitted. All declarations reside in
`namespace Papers.arxiv_2606_31264` and are re-exported by `Papers/arxiv_2606_31264.lean`.

### Canonical Combinatorial and Analytic Carriers

Rather than defining partition parity-sum functions by their generating-function shortcuts, every
arithmetic object in the paper is constructed directly on its combinatorial carrier and then bridged
to formal power series (`ℤ⟦X⟧`) and product-topology infinite sums (`PowerSeries.WithPiTopology`):

- **Ordinary, distinct, and general-family partitions (`Nat.Partition`, `Nat.Partition.distincts`)**:
  For any partition $\lambda \vdash n$, `oddPartSum λ` and `evenPartSum λ` sum its odd and even
  parts (`oddPartSum_add_evenPartSum`), with weight $\omega(\lambda) = \mathrm{oddPartSum}(\lambda)
  - \mathrm{evenPartSum}(\lambda)$ (`partSomeWeight`). For any family $\mathcal{P}: (n: \mathbb{N})
  \to \mathrm{Finset}(\mathrm{Nat.Partition}\ n)$, `familySome P n` sums `partSomeWeight` across
  `P n`, specializing to `some` ($SOME(n)$) on `Finset.univ` and `dsome` ($DSOME(n)$) on
  `Nat.Partition.distincts n`.
- **Overpartitions (`Nat.Partition.overpartitions`)**: `overpartitionSome n`
  ($\overline{SOME}(n)$) sums `partSomeWeight x.1` over all pairs $(\lambda, S) \in
  \mathrm{Nat.Partition.overpartitions}\ n$ (where $S$ is the `Finset` of overlined distinct part
  sizes), with proved fiberwise multiplicity identity `overpartitionSome_eq_sum_two_pow` and
  distinct/ordinary convolution `overpartitionSome_eq_convolution`.
- **Colored partitions (`Combinatorics.ColoredPartition`)**: Given a color-count sequence
  $c : \mathbb{N} \to \mathbb{N}$, `coloredSome c n` ($S_{\mathbf{c}}(n)$) sums
  `coloredPartSomeWeight` across all `c`-colored partitions of $n$, and `multipleColoredSome c k n`
  ($S_{\mathbf{c}, k}(n)$) restricts to colored partitions whose part sizes are multiples of $k$.
- **Sum-of-squares representations (`sumOfSquaresCount`) & Ramanujan theta functions**:
  `sumOfSquaresCount t m` ($r_t(m)$) counts signed integer tuples $x: \mathrm{Fin}\ t \to
  \mathbb{Z}$ with $\sum_i x_i^2 = m$, linked to powers of Ramanujan's $\varphi(q)$ via
  `coeff_ramanujanPhi_pow` and Jacobi's two- and four-square divisor-sum theorems
  (`sumOfSquaresCount_two_of_pos`, `sumOfSquaresCount_four_of_pos`).

---

## Section-to-Module Mapping

| Paper Section (`Nsome.tex`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| **Section 1** (lines 92–173; Eqs. (1.3)–(1.6)) | Combinatorial definitions of $SOME(n)$, $DSOME(n)$, $\overline{SOME}(n)$ and double-counting generating-function factorizations | `Defs.lean` (`some`, `dsome`, `overpartitionSome`, `someSeries_eq_partitionSeries_mul_someInnerSeries`, `dsomeSeries_eq_distinctsSeries_mul_dsomeInnerSeries`, `overpartitionSomeSeries_eq_two_mul_overpartitionSeries_mul_oddSomeInnerSeries`); `Monotonicity.lean` (`someSeries_eq_expand_two_partitionSeries_sq_mul_triangularWeightedSeries`) |
| **Section 2** (lines 174–221; Eqs. (2.1)–(2.5)) | Ramanujan theta series $\varphi(q)$, $\psi(q)$, Euler pentagonal series $f(-q)$, and Jacobi's formulas for $r_2(n)$ and $r_4(n)$ | `Defs.lean` (`sumOfSquaresFinset`, `sumOfSquaresCount`, `coeff_ramanujanPhi_pow`, `sumOfSquaresCount_two_of_pos`, `sumOfSquaresCount_four_of_pos`) |
| **Section 3, Theorems 3.1–3.7** (lines 222–613; Eqs. (3.7), (3.10), (3.13), (3.15), (3.18), (3.20), (3.25)) | Divisor-sum identity for $SOME(n)$, $r_2$/$r_4$/$r_{2^\alpha}$ recurrences and $\bmod\ 4, 8, 2^{\alpha+2}$ congruences for $\overline{SOME}(n)$, $2$-adic valuation divisor formula and pentagonal/triangular identity for $DSOME(n)$, and bilateral pentagonal recurrence for $\overline{SOME}(n)$ | `Congruences.lean` (`some_add_four_mul_sum_partition_mul_sigma`, `overpartitionSome_add_sum_sumOfSquaresCount_two`, `overpartitionSome_modEq_four`, `sum_sumOfSquaresCount_four_mul_overpartitionSome`, `overpartitionSome_modEq_eight`, `overpartitionSome_modEq_two_mul_sum_sumOfSquaresCount`, `overpartitionSome_modEq_zero_two_pow_iff`, `dsome_eq_sum_odd_sub_three_mul_sum_even`, `dsome_eq_finsum_some_sub_two_mul_sum`, `overpartitionSome_eq_some_add_dsome_add_finsum`) |
| **Section 3, Theorem 3.8–Corollary 3.15** (lines 614–795; Theorems 3.8 and 3.12) | Andrews–Merca $k = 1$ step-$2$ monotonicity for $SOME(n)$ and $\overline{SOME}(n)$, failure of step-$1$ monotonicity, parity-subsequence monotonicity, and odd-vs-even part-sum dominance | `Monotonicity.lean` (`some_sub_some_sub_two_ge_sum_triangular`, `some_sub_two_le_some`, `not_forall_pos_some_le_succ`, `monotone_some_even`, `monotoneOn_some_two_mul_sub_one`, `sum_evenPartSum_le_sum_oddPartSum`, `overpartitionSome_sub_two_le_overpartitionSome`, `not_forall_pos_overpartitionSome_le_succ`, `monotone_overpartitionSome_even`, `monotoneOn_overpartitionSome_two_mul_sub_one`, `sum_overpartitions_evenPartSum_le_oddPartSum`) |
| **Section 4, Eq. (4.1) and Theorems 4.1–4.4** (lines 797–941; Eqs. (4.2), (4.8)–(4.9), (4.11)–(4.12)) | Partition-family analogue $S_{\mathcal{P}}(n)$: weight congruence $\omega(\lambda) \equiv n \pmod{4}$, congruences $S_{\mathcal{P}}(4n) \equiv 0 \pmod{4}$ and $S_{\mathcal{P}}(2n) \equiv 0 \pmod{2}$, and residue-count characterizations modulo $3$ and modulo $k \ge 1$ via $\mathrm{lcm}(2, k)$ | `Analogues.lean` (`totalPartsMod`, `partSomeWeight_modEq_four`, `familySome_four_mul_modEq_zero`, `familySome_two_mul_modEq_zero`, `familySome_modEq_three`, `familySome_modEq_zero_three_iff`, `familySome_modEq_lcm`, `familySome_modEq_zero_iff_sum_lcm`) |
| **Section 5, Theorem 5.1–Corollary 5.6** (lines 943–1134; Eq. (5.1) and Theorem 5.2) | Colored-partition analogue $S_{\mathbf{c}}(n)$: generating series, Möbius-inversion equivalence $(\forall n \ge 1, S_{\mathbf{c}}(n) \equiv 0 \pmod{k}) \iff (\forall j \ge 1, k \mid j c_j)$, explicit $\bmod\ 3$ and $\bmod\ 4$ color criteria, $k$-multiple colored partitions $S_{\mathbf{c}, k}(n)$, and $k$-colored partitions $S_k(n)$ | `Analogues.lean` (`hasSum_coloredSomeSeries`, `forall_pos_coloredSome_modEq_zero_iff`, `forall_pos_coloredSome_modEq_zero_three_iff`, `forall_pos_coloredSome_modEq_zero_four_iff`, `multipleColoredSome_modEq_zero`, `dvd_coloredSome_const`, `coloredSome_const_modEq_zero`) |

---
