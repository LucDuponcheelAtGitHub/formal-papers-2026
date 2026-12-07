# Arithmetic Properties Satisfied by a Recent Integer Partition Function of Dombos (`arXiv:2606.17440`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, standard Lean axioms only) formalization of the preprint
*Arithmetic Properties Satisfied by a Recent Integer Partition Function of Dombos* by Robson da Silva
and James A. Sellers (`arXiv:2606.17440`).

## Formalization Notes

Every compiled theorem and lemma statement in Robson da Silva and James A. Sellers, *Arithmetic
Properties Satisfied by a Recent Integer Partition Function of Dombos* (`arXiv:2606.17440`, dated
16 June 2026; source file `DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`, without
an explicit `vN` version suffix in the staged archive), holds as stated. Below we record two minor
typographical slips in intermediate proof steps of Sections 4 and 5, together with their formal
Lean witnesses and repaired intermediate identities.

### 1. Lower Summation Index in Section 4 (`k, l = 1` vs. `k, l = 0`)

- **Source location**: `DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`,
  Section 4 (*Proof of Theorem 1.3*), lines 371–376 (`arXiv:2606.17440`).
- **Note**: Applying Jacobi's cube identity
  $f_1^3 = \sum_{n=0}^{\infty} (-1)^n (2n + 1) q^{n(n+1)/2}$ (`\eqref{Jacobi}`, line 280, which
  starts at $n = 0$) to `\eqref{eq28.5.1}` ($\sum_{n=0}^{\infty} dp(6n+4)\,q^n \equiv 2 f_2^3 f_3^3 \pmod{4}$),
  lines 371, 372, and 376 typeset the double sum with lower limit $k, l = 1$:
  $$2 \sum_{k, l = 1}^{\infty} (-1)^{k+l}(2k+1)(2l+1)\,q^{k(k+1) + 3l(l+1)/2} \equiv 2 \sum_{k, l = 1}^{\infty} q^{k(k+1) + 3l(l+1)/2} \pmod{4}.$$
  When $k \ge 1$ and $l \ge 1$, every exponent satisfies $k(k+1) + 3l(l+1)/2 \ge 2 + 3 = 5 > 0$, so
  the right-hand side has constant coefficient $0 \pmod{4}$, whereas at $n = 0$ the left-hand side
  has constant coefficient $dp(4) = 2 \not\equiv 0 \pmod{4}$ (corresponding to the two admissible
  partitions $4$ and $1 + 1 + 1 + 1$).
- **Lean witness & repaired step**: In `Papers.arxiv_2606_17440.ModFourFamily`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_four_mod_four` and
  `Papers.arxiv_2606_17440.coeff_zero_dissect_six_four_dombosPartitionSeries_zmod_four_ne_zero`
  verify that $[q^0]\sum_{n=0}^{\infty} dp(6n+4)\,q^n = dp(4) \equiv 2 \not\equiv 0 \pmod{4}$, while
  `Papers.arxiv_2606_17440.errata_lower_limit_one_exponent_pos` and
  `Papers.arxiv_2606_17440.coeff_zero_errata_partial_sum_zmod_four` show that every summand with
  $k, l \ge 1$ has strictly positive $q$-exponent and zero constant term. Indexing over $k, l \ge 0$
  gives the exact identity
  `Papers.arxiv_2606_17440.dissect_six_four_dombosPartitionSeries_zmod_four_eq_mul_ramanujanPsi`
  ($2\,\psi(q^2)\,\psi(q^3)$ in $(\mathbb{Z}/4\mathbb{Z})\llbracket q \rrbracket$), from which the
  binary-quadratic-form criterion $24n + 15 \ne 6x^2 + y^2 \implies dp(6n+4) \equiv 0 \pmod{4}$ and
  Theorem 1.3 follow unchanged.

### 2. Division Prefactor in Section 5 ("Dividing by $q$" vs. "Dividing by $q^2$")

- **Source location**: `DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex`,
  Section 5 (*Proofs of Theorems 1.4–1.6*), line 394 (`arXiv:2606.17440`).
- **Note**: Line 392 establishes the congruence
  $$\sum_{n=0}^{\infty} dp(9n+7)\,q^{3n+2} \equiv 4 q^2 \frac{f_6^5 f_{18}^3}{f_3^6 f_{12}} \pmod{3}.$$
  Line 394 writes *"Dividing by $q$ and replacing $q^3$ by $q$ yields"* before displaying line 396:
  $$\sum_{n=0}^{\infty} dp(9n+7)\,q^n \equiv \frac{f_2^5 f_6^3}{f_1^6 f_4} \pmod{3}.$$
  Cancelling the $q^2$ factor in $q^{3n+2}$ and $4 q^2$ requires dividing by $q^2$ rather than $q$
  (dividing by $q$ leaves an extra factor of $q$ with constant coefficient $0$, whereas
  $dp(7) = 4 \equiv 1 \pmod{3}$).
- **Lean witness & repaired step**: In `Papers.arxiv_2606_17440.ModThreeCongruences`,
  `Papers.arxiv_2606_17440.dombosPartitionCount_seven_zmod_three` and
  `Papers.arxiv_2606_17440.coeff_zero_X_mul_dissect_nine_seven_ne_dissect_nine_seven_zmod_three`
  verify that $dp(7) \equiv 1 \not\equiv 0 \pmod{3}$ so
  $q \sum_{n \ge 0} dp(9n+7)\,q^n \ne \sum_{n \ge 0} dp(9n+7)\,q^n$ in
  $(\mathbb{Z}/3\mathbb{Z})\llbracket q \rrbracket$, while
  `Papers.arxiv_2606_17440.X_sq_mul_expand_three_dissect_nine_seven_zmod_three` and
  `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three` formalize both line
  392 and the resulting line 396 identity after dividing by $q^2$ and replacing $q^3$ by $q$.

## Source & Attribution

- **Title**: *Arithmetic Properties Satisfied by a Recent Integer Partition Function of Dombos*
- **Authors**: Robson da Silva and James A. Sellers
- **Copyright**: Copyright © 2026 Robson da Silva and James A. Sellers (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2606.17440 (`arXiv:2606.17440v1`, dated 16 June 2026; staged source file `DombosPartitionCongruences_daSilvaSellers_BSMM_15June2026.tex` without an explicit `vN` suffix)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2606_17440/`, `Papers/arxiv_2606_17440.lean`, and the accompanying documentation (`README.md`) constitute an AI-generated formalization adapted from the source preprint by translating and proving its mathematical definitions, identities, and theorems in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Let $dp(n)$ denote the number of integer partitions of a nonnegative integer $n$ whose parts are
either divisible by $4$ or congruent to $\pm 1 \pmod{6}$ (introduced in Dombos's work on grounded
partitions of type $D_4^{(3)}$). Every compiled definition, generating-function identity, $2$- and
$3$-dissection lemma, and arithmetic congruence across Sections 1–5 of `arXiv:2606.17440` is
formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero imported megatheorems and zero unproved hypotheses:

1. **Ordinary partition congruences and Dombos generating functions (Sections 1–2)**:
   Ramanujan's classical congruences $p(5n+4) \equiv 0 \pmod{5}$, $p(7n+5) \equiv 0 \pmod{7}$, and
   $p(11n+6) \equiv 0 \pmod{11}$; the combinatorial definition of $dp(n)$ via restricted integer
   partitions (`Nat.Partition.restricted`); both formal (`PowerSeries`) and analytic
   (`‖q‖ < 1`, `TauCeti.qPochhammerInf`) forms of the infinite-product generating function
   $$G(q) = \sum_{n=0}^{\infty} dp(n)\,q^n = \frac{1}{(q; q^6)_\infty (q^5; q^6)_\infty (q^4; q^4)_\infty} = \frac{f_2 f_3}{f_1 f_4 f_6};$$
   and all compiled $2$- and $3$-dissection identities and Jacobi's cube identity in Section 2.
2. **Congruences modulo $2$, $4$, and $8$ (Section 1 Theorem 1.2 and Section 3)**:
   Using the signed generating function $H(q) = G(-q) = \sum_{n=0}^{\infty} (-1)^n dp(n)\,q^n$,
   $$dp(6n + 4) \equiv 0 \pmod{2}, \qquad dp(18n + 10) \equiv 0 \pmod{4}, \qquad dp(54n + 52) \equiv 0 \pmod{8}$$
   for all $n \ge 0$.
3. **Prime-indexed family modulo $4$ (Section 1 Theorem 1.3 and Section 4)**:
   From $\sum_{n=0}^{\infty} dp(6n+4)\,q^n \equiv 2 f_2^3 f_3^3 \pmod{4}$, the binary-quadratic-form
   criterion $dp(6n+4) \equiv 0 \pmod{4}$ whenever $24n + 15$ is not of the form $6x^2 + y^2$,
   quadratic reciprocity $\left(\frac{-6}{p}\right) = -1$ for primes $p \equiv 17, 23 \pmod{24}$,
   and parity of the $p$-adic valuation $\nu_p(6x^2 + y^2)$, yielding for all $k, m \ge 0$ with
   $p \nmid m$:
   $$dp\!\left(6 p^{2k+1} m + \frac{15 p^{2k+2} + 1}{4}\right) \equiv 0 \pmod{4}.$$
4. **Congruences, internal congruence, and infinite family modulo $3$ (Section 1 Theorems 1.4–1.6 and Section 5)**:
   For all $n \ge 0$ and all $\alpha \ge 1$,
   $$dp(27n + 16) \equiv 0 \pmod{3}, \qquad dp(27n + 7) \equiv dp(3n + 1) \pmod{3},$$
   $$dp\!\left(3^{2\alpha + 1} n + \frac{7 \cdot 9^\alpha + 1}{4}\right) \equiv 0 \pmod{3}.$$

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (introductory $p(n)$ congruences, $dp(n)$, `\eqref{gf1}`) & Section 2 (`\eqref{gf2}`, preliminary dissections) | `Papers.arxiv_2606_17440.DombosPartition` (with reusable $q$-series & modular infrastructure in `PaperLib.NumberTheory.QSeries` and `PaperLib.NumberTheory.ModularForms.PartitionCongruence`) | `Papers.arxiv_2606_17440.IsDombosPart`, `Papers.arxiv_2606_17440.dombosPartitions`, `Papers.arxiv_2606_17440.dombosPartitionCount`, `Papers.arxiv_2606_17440.dombosPartitionSeries`, `Papers.arxiv_2606_17440.ramanujan_partition_congruences`, `Papers.arxiv_2606_17440.dombosPartitionSeries_mul_tprod_gf1`, `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf1`, `Papers.arxiv_2606_17440.dombosPartitionSeries_eq_gf2`, `Papers.arxiv_2606_17440.dombosPartitionSeries_analytic_gf2` |
| Section 1 Theorem `\ref{Th1}` (`\eqref{c1}`, `\eqref{c3}`, `\eqref{c4}`) & Section 3 | `Papers.arxiv_2606_17440.ModTwoCongruences` | `Papers.arxiv_2606_17440.signedDombosCount`, `Papers.arxiv_2606_17440.signedDombosSeries`, `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries`, `Papers.arxiv_2606_17440.dissect_six_four_signedDombosSeries_zmod_eight`, `Papers.arxiv_2606_17440.dissect_eighteen_sixteen_signedDombosSeries_zmod_eight`, `Papers.arxiv_2606_17440.dombosPartitionCount_mod_two_four_eight_congruences` |
| Section 1 Theorem `\ref{Th2}` & Section 4 (`\eqref{eq3n+1}`, `\eqref{eq28.5.1}`) | `Papers.arxiv_2606_17440.ModFourFamily` | `Papers.arxiv_2606_17440.dissect_three_one_dombosPartitionSeries`, `Papers.arxiv_2606_17440.dissect_six_four_dombosPartitionSeries_zmod_four`, `Papers.arxiv_2606_17440.dombosPartitionCount_six_mul_add_four_modEq_zero_of_not_six_sq_add_sq`, `Papers.arxiv_2606_17440.legendreSym_neg_six_of_mod_twenty_four`, `Papers.arxiv_2606_17440.even_multiplicity_six_sq_add_sq`, `Papers.arxiv_2606_17440.dombosPartitionCount_mod_four_prime_family` |
| Section 1 Theorems `\ref{Th3}`, `\ref{internal_cong}`, `\ref{Th4}` & Section 5 (`\eqref{eq29.5.1}`) | `Papers.arxiv_2606_17440.ModThreeCongruences` | `Papers.arxiv_2606_17440.dissect_nine_seven_dombosPartitionSeries_zmod_three_dissect`, `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_sixteen_modEq_zero`, `Papers.arxiv_2606_17440.dombosPartitionCount_twenty_seven_mul_add_seven_modEq`, `Papers.arxiv_2606_17440.dombosPartitionCount_three_pow_odd_family` |
| Umbrella re-export | `Papers.arxiv_2606_17440` | Re-exports all four paper modules |
