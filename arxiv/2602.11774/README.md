# Formalization of `arXiv:2602.11774v1`: Type I and Type II Congruence Families for the Erdős–Straus Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kyle Bradford's *A solution to the Straus Erdős Conjecture*
(`Perhaps.tex`, `arXiv:2602.11774v1`). This formalization proves every valid result established in
`Perhaps.tex`—the opening prime-case classification, `Proposition 1`, `Lemma 1`, `Lemma 2`,
fixed-`(p, k)` two-unit-fraction reductions, all eight explicit $k = 0$ congruence identities, and
the sharp repaired `Proposition 2`—while documenting the statement discrepancy in `Proposition 2`
(with compiling counterexamples at $p = 2, 3, 5$) and the unproved covering-system claim for
`PaperLib.Nat.ErdosStrausConjecture` (with formal non-covering obstructions) in
[Formalization Notes](#formalization-notes).

## Formalization Notes

All references below are to the compiled source `Perhaps.tex`
(`arXiv:2602.11774v1`, dated `2026-02-12`).

### 1. Proposition 2 (`Perhaps.tex`, lines 109–111)

**Source statement (`arXiv:2602.11774v1`, lines 109–111):**
> *Proposition 2.* Given a prime $p$, if a Type II solutions exists, then there exists a positive
> integer $k$ so that $x = \frac{p + (4k+3)}{4}$.

**Statement discrepancy:** Two conditions in the literal statement require adjustment:
1. **Omitted congruence assumption $p \equiv 1 \pmod 4$:** Unlike `Proposition 1` (line 84) and the
   later clarification on line 121 (*"Remember we are only considering primes $p \equiv 1 \bmod 4$"*),
   `Proposition 2` says simply *"Given a prime $p$"*. For $p = 2$ (unique solution $(1, 2, 2)$, which
   has $2 \mid 2$ and is Type II) and for primes $p \equiv 3 \pmod 4$ (for example $p = 3$ with Type II
   solution $(1, 6, 6)$), $p + (4k + 3)$ is never divisible by $4$ for any integer $k$.
2. **Nonnegative vs. positive $k$:** Even for primes $p \equiv 1 \pmod 4$, the index $k = 0$ is
   necessary (matching `Proposition 1`, `Lemma 2` on line 117, and the explicit family on line 133).
   At $p = 5$, $(x, y, z) = (2, 5, 10)$ is a Type II solution with $x = 2 = \frac{5 + (4\cdot 0 + 3)}{4}$
   ($k = 0$), and no Type II solution for $p = 5$ satisfies $x = \frac{5 + (4k + 3)}{4}$ with any
   positive integer $k \ge 1$.

**Lean counterexamples (on genuine primes and Type II solutions):**
- `Papers.arxiv_2602_11774.proposition_two_counterexample_two`
  (`Papers/arxiv_2602_11774/TypeTwo.lean`): verifies `Nat.Prime 2`,
  `PaperLib.Nat.IsErdosStrausSolution.IsTypeII 2 1 2 2`, and `∀ k : ℤ, (1 : ℚ) ≠ (2 + (4 * k + 3)) / 4`.
- `Papers.arxiv_2602_11774.proposition_two_counterexample_three`
  (`Papers/arxiv_2602_11774/TypeTwo.lean`): verifies `Nat.Prime 3`,
  `PaperLib.Nat.IsErdosStrausSolution.IsTypeII 3 1 6 6`, and `∀ k : ℤ, (1 : ℚ) ≠ (3 + (4 * k + 3)) / 4`.
- `Papers.arxiv_2602_11774.proposition_two_counterexample_five`
  (`Papers/arxiv_2602_11774/TypeTwo.lean`): verifies `Nat.Prime 5`, `5 % 4 = 1`,
  `PaperLib.Nat.IsErdosStrausSolution.IsTypeII 5 2 5 10`, and
  `∀ k : ℕ, 0 < k → (2 : ℚ) ≠ (5 + (4 * k + 3)) / 4`.
- `Papers.arxiv_2602_11774.proposition_two_no_pos_k_at_five`
  (`Papers/arxiv_2602_11774/TypeTwo.lean`): proves
  `¬ ∃ x y z k : ℕ, 0 < k ∧ PaperLib.Nat.IsErdosStrausSolution.IsTypeII 5 x y z ∧ 4 * x = 5 + (4 * k + 3)`.

**Amended statement (`Papers/arxiv_2602_11774/TypeTwo.lean`):**
- `Papers.arxiv_2602_11774.proposition_two_repaired` (and rational form
  `Papers.arxiv_2602_11774.proposition_two_repaired_rat`): for every prime $p \equiv 1 \pmod 4$
  and every Type II solution $(x, y, z)$ for $p$, there exists a nonnegative integer
  $k : \mathbb{N}$ such that $4x = p + (4k + 3)$, i.e., $x = \frac{p + (4k+3)}{4}$.

### 2. Note on Unproved Covering Claim (`Perhaps.tex`, lines 53, 65, 121–122, 139)

While the title and abstract describe an outline of a solution to the Erdős–Straus conjecture via a
covering system, line 139 explicitly leaves the covering-system step unproved (*"The last thing that
we must show is that this is a covering system."*). In particular, the eight $k = 0$ congruence
classes displayed on lines 123–138 do not cover all primes $p \equiv 1 \pmod 4$:
`Papers.arxiv_2602_11774.prime_89_not_covered_by_k0` (`Papers/arxiv_2602_11774/SpecialCases.lean`)
verifies that the prime $p = 89 \equiv 1 \pmod 4$ falls outside all eight $k = 0$ classes (and
indeed all admissible Bradford congruences at $k = 0$). More generally,
`Papers.arxiv_2602_11774.one_not_covered_by_bradford`
(`Papers/arxiv_2602_11774/CongruenceFamilies.lean`) proves that the residue $1$ misses both the
Type I and Type II Bradford congruence classes for every admissible pair $(k, \ell)$, and
`Papers.arxiv_2602_11774.not_finite_covering_system_bradford`
(`Papers/arxiv_2602_11774/SpecialCases.lean`) deduces that no finite subcollection of Bradford
congruence classes covers $\{n \equiv 1 \pmod 4\}$ (every finite collection leaves an entire
arithmetic progression $m \equiv 1 \pmod L$ with $4 \mid L$ uncovered). Accordingly,
`PaperLib.Nat.ErdosStrausConjecture` is not proved by `Perhaps.tex` or by this formalization.

## Source & Attribution

- **Title**: *A solution to the Straus Erdős Conjecture*
- **Author(s)**: Kyle Bradford
- **Source**: https://arxiv.org/abs/2602.11774 (`arXiv:2602.11774v1`, dated `2026-02-12`)
- **Copyright**: Copyright © 2026 Kyle Bradford (retained by the author under the license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL:
  https://creativecommons.org/licenses/by/4.0/, legalcode:
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work is provided without warranties as set forth in
  Section 5 of CC BY 4.0 (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2602_11774/*.lean`),
  together with `README.md`, is an
  AI-generated formalization adapted from `Perhaps.tex` (translating
  definitions, propositions, lemmata, and proofs into Lean 4 and documenting the Proposition 2
  statement discrepancy in `## Formalization Notes`). No endorsement by or affiliation with the original author
  or copyright holder is implied.

## Scope

- **What is formalized**: All mathematical definitions, prime-case decompositions ($p = 2$,
  $p \equiv 3 \pmod 4$, divisibility constraints $p \nmid x$ and $p \mid z$, Type I/II partition),
  `Proposition 1`, the fixed-`(p, k)` two-unit-fraction characterizations for Type I and Type II
  solutions, `Lemma 1` (with `Papers.arxiv_2602_11774.coprime_four_mul_add_three_bradfordModulus`
  and `Papers.arxiv_2602_11774.exists_pos_mul_modEq_neg_one` establishing existence of positive
  residues $n$ whenever $\gcd(\ell, 4k+3) = 1$, and the solution/Type-I theorems generalized to
  omit redundant coprimality/positivity hypotheses), repaired `Proposition 2` (with compiling
  counterexamples to the literal statement), `Lemma 2` (likewise stated cleanly without redundant
  coprimality hypotheses), all eight explicit $k = 0$ congruence-class identities modulo
  $44, 20, 8, 140$, concrete prime witnesses (including $5, 13, 17, 29, 41, 137, 233$), and the
  non-covering obstructions `Papers.arxiv_2602_11774.one_not_covered_by_bradford` and
  `Papers.arxiv_2602_11774.not_finite_covering_system_bradford` showing that the residue $1$
  misses every admissible Bradford congruence class and hence no finite subcollection covers
  $\{m \equiv 1 \pmod 4\}$.
- **What is not proved**: Although the title and abstract frame the paper as outlining a solution to
  the Erdős–Straus conjecture, `Perhaps.tex` (line 139) stops short of proving that its congruence
  families form a covering system for all primes $p \equiv 1 \pmod 4$ (*"The last thing that we
  must show is that this is a covering system."*). Consequently, the Erdős–Straus conjecture
  (`PaperLib.Nat.ErdosStrausConjecture`) remains open and is **not** proved in `Perhaps.tex` or in this
  formalization.

## Source-to-Module Mapping

| Source location (`Perhaps.tex`, `arXiv:2602.11774v1`) | Lean module & key declarations |
|:--- |:--- |
| Abstract, $p = 2$, $p \equiv 3 \pmod 4$, $p \nmid x$, $p \mid z$, Type I/II (lines 65, 77–81) | `PaperLib.NumberTheory.Diophantine.ErdosStraus.Basic` (`PaperLib.Nat.IsErdosStrausSolution`, `PaperLib.Nat.ErdosStrausConjecture`, `PaperLib.Nat.erdosStrausConjecture_iff_prime_mod_four_eq_one`, `PaperLib.Nat.existsUnique_isErdosStrausSolution_two`, `PaperLib.Nat.four_div_eq_greedy_of_mod_four_eq_three`) and `Papers.arxiv_2602_11774.SpecialCases` (`Papers.arxiv_2602_11774.prime_solution_structure`) |
| Proposition 1 & Type I reduction (lines 83–101) | `Papers.arxiv_2602_11774.TypeOne` (`Papers.arxiv_2602_11774.typeI_four_mul_sub_eq_gcd`, `Papers.arxiv_2602_11774.typeI_thd_mul_gcd_eq`, `Papers.arxiv_2602_11774.proposition_one`, `Papers.arxiv_2602_11774.typeI_fixed_k_iff_two_unit_fractions`) |
| Lemma 1 & ordering remark (lines 103–107) | `Papers.arxiv_2602_11774.CongruenceFamilies` (`Papers.arxiv_2602_11774.bradfordModulus`, `Papers.arxiv_2602_11774.lemma_one_divisibility`, `Papers.arxiv_2602_11774.lemma_one_rat_eq`, `Papers.arxiv_2602_11774.lemma_one_solution`, `Papers.arxiv_2602_11774.lemma_one_isTypeI`) |
| Proposition 2 & Type II reduction (lines 109–115) | `Papers.arxiv_2602_11774.TypeTwo` (`Papers.arxiv_2602_11774.ceil_div_four_le_fst`, `Papers.arxiv_2602_11774.proposition_two_counterexample_two`, `Papers.arxiv_2602_11774.proposition_two_counterexample_three`, `Papers.arxiv_2602_11774.proposition_two_counterexample_five`, `Papers.arxiv_2602_11774.proposition_two_no_pos_k_at_five`, `Papers.arxiv_2602_11774.proposition_two_repaired`, `Papers.arxiv_2602_11774.typeII_fixed_k_iff_two_unit_fractions`) |
| Lemma 2, covering congruences & non-covering at $1$ (lines 117–122) | `Papers.arxiv_2602_11774.CongruenceFamilies` (`Papers.arxiv_2602_11774.coprime_four_mul_add_three_bradfordModulus`, `Papers.arxiv_2602_11774.exists_pos_mul_modEq_neg_one`, `Papers.arxiv_2602_11774.lemma_two_divisibility`, `Papers.arxiv_2602_11774.lemma_two_rat_eq`, `Papers.arxiv_2602_11774.lemma_two_solution`, `Papers.arxiv_2602_11774.lemma_two_isTypeII`, `Papers.arxiv_2602_11774.one_not_covered_by_bradford`) |
| Eight $k = 0$ identities, primes $5, 13, 17, 29$ & finite non-covering (lines 123–139) | `Papers.arxiv_2602_11774.SpecialCases` (`Papers.arxiv_2602_11774.k0_mod_44_typeI` through `Papers.arxiv_2602_11774.k0_mod_140_typeII`, `Papers.arxiv_2602_11774.primes_mod_four_eq_one_lt_30`, `Papers.arxiv_2602_11774.k0_witness_first_four_primes`, `Papers.arxiv_2602_11774.k0_witness_remaining_classes`, `Papers.arxiv_2602_11774.prime_89_not_covered_by_k0`, `Papers.arxiv_2602_11774.not_finite_covering_system_bradford`) |
