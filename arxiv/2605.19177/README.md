# A Formula of Counting Divisors in Integers Rings: A Generalization of the Divisor Function $d_0(n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ángel Martínez-Avelar and Mario Pineda-Ruelas, *A formula of counting
divisors in integers rings: a generalization of the divisor function $d_0(n)$*
(`arXiv:2605.19177v1`, dated `2026-05-18`).

## Formalization Notes

The notes below record three statement discrepancies identified in the compiled LaTeX source
`angel-mario.tex` (`arXiv:2605.19177v1`, dated `2026-05-18`) during
formalization, together with the amended formulations and compiling counterexamples verified in
Lean 4 under standard Lean axioms.

---

### 1. Reversed Set Inclusion in the Definition of Maximal Principal Ideal Divisor

- **Source location**: Section 1.1, item 2 (`angel-mario.tex`,
  line 71).
- **Printed text**:
  > $(b)$ is a **maximal principal ideal divisor** of $I$ if it is principal and there is no
  > principal ideal divisor $J$ of $I$ such that $(b) \subsetneq J \subseteq I$.
- **Note**: In a Dedekind domain, ideal divisibility $J \mid I$ is equivalent to reverse
  set inclusion $I \subseteq J$. If both $(b)$ and $J$ are ideal divisors of $I$, then
  $I \subseteq (b)$ and $I \subseteq J$. The printed condition $(b) \subsetneq J \subseteq I$
  would force $I \subseteq (b) \subsetneq J \subseteq I$, which is impossible for any ideal $J$.
  Under the printed inclusion direction, every principal ideal divisor — in particular the unit
  ideal $\mathcal{O}_K = (1)$ — vacuously satisfies the condition for every nonzero ideal $I$.
- **Intended formulation**: Maximality is with respect to ideal divisibility (equivalently,
  minimality with respect to set inclusion): a principal ideal divisor $(b)$ of $I$ is maximal if
  there is no principal ideal divisor $J$ of $I$ such that $(b) \mid J$ and $J \neq (b)$, i.e.,
  $I \subseteq J \subsetneq (b)$.
- **Formalization and compiling counterexample**:
  - Amended definition and set-inclusion equivalence:
    `Papers.arxiv_2605_19177.Ideal.IsMaximalPrincipalDivisor` and
    `Papers.arxiv_2605_19177.Ideal.isMaximalPrincipalDivisor_iff_not_exists_lt` in
    `Papers/arxiv_2605_19177/IdealDivisors.lean`.
  - Compiling counterexample on $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$:
    `Papers.arxiv_2605_19177.QuadraticExamples.erratum_maximal_principal_reversed_inclusion` in
    `Papers/arxiv_2605_19177/QuadraticExamplesSmall.lean` verifies that for
    $I = (1 + \sqrt{10}) \subseteq \mathcal{O}_{\mathbb{Q}(\sqrt{10})}$, the unit ideal
    $\top = (1)$ is a principal ideal divisor of $I$ that vacuously satisfies
    $\neg \exists J,\; \mathrm{IsPrincipalIdealDivisor}\; J\; I \land \top < J \land J \le I$,
    yet $\top$ is not a maximal principal ideal divisor of $I$ (since $I$ itself is a proper
    principal divisor of $I$).

---

### 2. Greatest vs. Maximal Common Principal Ideal Divisor

- **Source location**: Section 1.1, item 4 (`angel-mario.tex`,
  line 73).
- **Printed text**:
  > $(\ell)$ is a **maximal common principal ideal divisor** of $(\alpha)$ and $(\beta)$ if for
  > any other common principal ideal divisor $(\gamma)$ it holds that $(\gamma) \mid (\ell)$.
- **Note**: Requiring $(\gamma) \mid (\ell)$ for *every* common principal ideal divisor
  $(\gamma)$ defines a *greatest* common principal ideal divisor (a top element in the divisibility
  poset of common principal divisors), rather than a *maximal* one. In a non-PID ring of integers,
  such a greatest common principal ideal divisor need not exist — indeed, Remark 2 and Example 1
  (`angel-mario.tex`, lines 165–183) explicitly note that maximal principal ideal divisors are not
  unique, which precludes a greatest element whenever two distinct maximal divisors exist. In the
  proof of Theorem 1 (lines 150–158), only maximality (no proper principal
  multiple of $(\ell)$ dividing both $(\alpha)$ and $(\beta)$) is needed.
- **Intended formulation**: A common principal ideal divisor $(\ell)$ of $(\alpha)$ and $(\beta)$
  is maximal if for every common principal ideal divisor $(\gamma)$ with $(\ell) \mid (\gamma)$,
  one has $(\gamma) = (\ell)$ (equivalently, $(\ell)$ is a maximal principal ideal divisor of the
  ideal $(\alpha, \beta)$).
- **Formalization and compiling counterexample**:
  - Amended definition, equivalence, and existence theorem:
    `Papers.arxiv_2605_19177.Ideal.IsMaximalCommonPrincipalDivisor`,
    `Papers.arxiv_2605_19177.Ideal.isMaximalCommonPrincipalDivisor_iff_span_pair`, and
    `Papers.arxiv_2605_19177.Ideal.exists_isMaximalCommonPrincipalDivisor` in
    `Papers/arxiv_2605_19177/IdealDivisors.lean` (alongside the literal greatest-divisor predicate
    `Papers.arxiv_2605_19177.Ideal.IsGreatestCommonPrincipalDivisor`).
  - Compiling counterexample on $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$:
    `Papers.arxiv_2605_19177.QuadraticExamples.erratum_no_greatest_common_principal_divisor_quad10`
    in `Papers/arxiv_2605_19177/QuadraticExamplesSmall.lean` proves that the paper's own Example 1
    elements $\alpha = 18$ and $\beta = 10 + \sqrt{10}$ admit no greatest common principal ideal
    divisor in $\mathcal{O}_{\mathbb{Q}(\sqrt{10})}$, because $(-2 + \sqrt{10})$ (norm $6$) and
    $(1 + \sqrt{10})$ (norm $9$) are distinct maximal common principal ideal divisors.

---

### 3. Ideal Factorizations in the $\mathbb{Q}(\sqrt{399})$ Four-Factor Example

- **Source location**: Section 3 (`angel-mario.tex`, lines 347–354).
- **Printed text**:
  > The above is not true for four or more factors; for this, consider the field
  > $K = \mathbb{Q}(\sqrt{399})$ and the non-principal prime ideals
  > $\mathfrak{p}_1 = (2, 1 + \sqrt{399})$, $\mathfrak{p}_2 = (3, \sqrt{399})$,
  > $\mathfrak{p}_3 = (7, \sqrt{399})$ and $\mathfrak{p}_4 = (19, \sqrt{399})$. We have that
  > $$(\sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4,$$
  > but
  > $$(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_2 \quad \text{and} \quad (2 + \sqrt{399}) = \mathfrak{p}_3 \mathfrak{p}_4.$$
- **Note**: In $\mathcal{O}_{\mathbb{Q}(\sqrt{399})} = \mathbb{Z}[\sqrt{399}]$, the four
  ideals $\mathfrak{p}_1, \mathfrak{p}_2, \mathfrak{p}_3, \mathfrak{p}_4$ are indeed distinct
  non-principal prime ideals of norms $2, 3, 7, 19$, respectively, but none of the three printed
  ideal equalities holds:
  1. $N((\sqrt{399})) = 399 = 3 \cdot 7 \cdot 19 \neq 798 = N(\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4)$.
     In fact, $(\sqrt{399}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$ is a product of three
     non-principal prime ideals (hence $\sqrt{399}$ is irreducible), while
     $\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$ is non-principal.
  2. $N((19 + \sqrt{399})) = |19^2 - 399| = 38 = 2 \cdot 19 \neq 6 = N(\mathfrak{p}_1 \mathfrak{p}_2)$.
     In fact, $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_4$, while
     $\mathfrak{p}_1 \mathfrak{p}_2$ is non-principal.
  3. $N((2 + \sqrt{399})) = |2^2 - 399| = 395 = 5 \cdot 79 \neq 133 = N(\mathfrak{p}_3 \mathfrak{p}_4)$,
     and $\mathfrak{p}_3 \mathfrak{p}_4$ is non-principal.
- **Status of the surrounding mathematical claim**: The general statement illustrated here — that a
  principal ideal factoring as a product of four non-principal prime ideals need not have an
  irreducible generator — holds and is formalized both in general
  (`Papers.arxiv_2605_19177.IsDedekindDomain.not_irreducible_of_span_eq_mul_four_with_principal_pair`
  in `Papers/arxiv_2605_19177/PrincipalDivisorFormula.lean`) and via a concrete number-field
  witness from the paper's own Example 3: in $\mathcal{O}_{\mathbb{Q}(\sqrt{219})}$,
  $(3 + \sqrt{219}) = \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_5 \mathfrak{p}_7$ is a product of
  four non-principal prime ideals, yet $3 + \sqrt{219}$ is reducible
  (`Papers.arxiv_2605_19177.QuadraticExamples.quad219_example3` in
  `Papers/arxiv_2605_19177/QuadraticExamplesLarge.lean`).
- **Lean 4 counterexample and formalization**:
  `Papers.arxiv_2605_19177.QuadraticExamples.quad399_erratum_disproof` in
  `Papers/arxiv_2605_19177/QuadraticExamplesLarge.lean` proves that
  $\mathfrak{p}_1, \mathfrak{p}_2, \mathfrak{p}_3, \mathfrak{p}_4$ are non-principal prime ideals,
  disproves all three printed ideal equalities, proves the non-principality of
  $\mathfrak{p}_1 \mathfrak{p}_2 \mathfrak{p}_3 \mathfrak{p}_4$, $\mathfrak{p}_1 \mathfrak{p}_2$,
  and $\mathfrak{p}_3 \mathfrak{p}_4$, and establishes $(\sqrt{399}) = \mathfrak{p}_2 \mathfrak{p}_3
  \mathfrak{p}_4$, `Irreducible √399`, and $(19 + \sqrt{399}) = \mathfrak{p}_1 \mathfrak{p}_4$.

## Source & Attribution

- **Title**: *A formula of counting divisors in integers rings: a generalization of the divisor
  function $d_0(n)$*
- **Author(s)**: Ángel Martínez-Avelar, Mario Pineda-Ruelas
- **Copyright**: Copyright © 2026 Ángel Martínez-Avelar, Mario Pineda-Ruelas (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19177v1 (`arXiv:2605.19177v1`, `2026-05-18`); arXiv
  math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All formalizable definitions, lemmas, propositions, theorems, corollaries, remarks, and concrete
quadratic number field examples from `angel-mario.tex` are proved
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero additional axioms.

All declarations are isolated inside `namespace Papers.arxiv_2605_19177` and stated on standard
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`ClassGroup`, `NumberField.RingOfIntegers`,
`Ideal.absNorm`, `IsDedekindDomain.HeightOneSpectrum`, `AddChar`,
`AddCommGroup.davenportConstant`, and `QuadraticAlgebra`). In addition to the main theorems, the
class group structures asserted in Examples 2 and 3 — $\mathrm{Cl}(\mathbb{Q}(\sqrt{195})) \cong
C_2 \times C_2$ and $\mathrm{Cl}(\mathbb{Q}(\sqrt{219})) \cong \mathbb{Z}/4\mathbb{Z}$ (the latter
cited from LMFDB in the paper) — are proved unconditionally via Minkowski's bound.

Three statement discrepancies in the source preprint (reversed inclusion in Section 1.1 item 2,
greatest vs. maximal common principal ideal divisor in Section 1.1 item 4, and the three printed
ideal identities for $\mathbb{Q}(\sqrt{399})$ in Section 3) are documented with compiling
counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_19177.lean` | Root module re-exporting all six leaves |
| `Papers/arxiv_2605_19177/ZeroSumCount.lean` | Subsequence counting formula via character orthogonality (additive & multiplicative forms, trivial-group collapse, $\mathbb{Z}/4\mathbb{Z}$ witness) |
| `Papers/arxiv_2605_19177/IdealDivisors.lean` | Ideal-divisor predicates, character orthogonality lemma, Davenport constant characterization, norm criterion for non-principal primes, and cyclic class group ideal decomposition theorem with Remarks 1–3 |
| `Papers/arxiv_2605_19177/PrincipalDivisorFormula.lean` | Principal ideal divisor counting formula, PID/UFD collapse & classical $d_0(n)$ bridge, $n(\alpha) = 2$ irreducibility criterion (`ℕ` and `ℕ∞`), two-/three-factor irreducibility, and four-factor reducibility criterion |
| `Papers/arxiv_2605_19177/QuadraticFieldTools.lean` | Reusable modular-quotient, ideal-norm, coprime-factorization, Pell-unit norm-descent, and inert-prime lemmas over $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$ |
| `Papers/arxiv_2605_19177/QuadraticExamplesSmall.lean` | Examples 1 ($\mathbb{Q}(\sqrt{10})$, $h = 2$, Section 1.1 formalization notes counterexamples) and 2 ($\mathbb{Q}(\sqrt{195})$, $\mathrm{Cl}(K) \cong C_2 \times C_2$, unequal maximal divisor lengths) |
| `Papers/arxiv_2605_19177/QuadraticExamplesLarge.lean` | Example 3 ($\mathbb{Q}(\sqrt{219})$, $\mathrm{Cl}(K) \cong C_4$, full divisor classification of $3 + \sqrt{219}$) and compiling disproof of the $\mathbb{Q}(\sqrt{399})$ identities |

## Source-to-Lean Correspondence

All Lean identifiers below are in `namespace Papers.arxiv_2605_19177`.

| Source Item (`angel-mario.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.1, ideal divisor definitions (lines 68–74) | `Ideal.IsIdealDivisor`, `Ideal.isIdealDivisor_prod_pow_iff`, `Ideal.IsPrincipalIdealDivisor`, `Ideal.IsMaximalPrincipalDivisor`, `Ideal.isMaximalPrincipalDivisor_iff_not_exists_lt`, `Ideal.IsCommonPrincipalDivisor`, `Ideal.IsMaximalCommonPrincipalDivisor`, `Ideal.IsGreatestCommonPrincipalDivisor` | `IdealDivisors.lean` |
| Section 1.2, Character Orthogonality Lemma (lines 85–95) | `AddChar.inv_card_mul_sum_apply_eq_ite`, `AddChar.inv_natCard_mul_sum_apply_eq_ite`, `CommGroup.inv_natCard_mul_sum_monoidHom_complex_eq_ite` | `IdealDivisors.lean` |
| Section 1.2, Davenport constant definition & cyclic case (lines 105–106) | `AddCommGroup.isLeast_davenportConstant`, `AddCommGroup.davenportConstant_eq_davenportConst` (plus `IsCyclic.davenportConstant_eq_card`) | `IdealDivisors.lean` |
| Section 1.2, Proposition 1 (lines 111–121) | `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_abs_norm_eq`, `NumberField.RingOfIntegers.not_isPrincipal_of_not_exists_natAbs_norm_eq` | `IdealDivisors.lean` |
| Section 2, Theorem 1 (lines 129–159) & Remark 1 (lines 161–163) | `IsDedekindDomain.exists_span_mul_prod_nonPrincipal_prime_le_card_sub_one`, `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_nonPrincipal_prime`, `NumberField.RingOfIntegers.exists_ideal_eq_span_mul_prod_prime_or_top` | `IdealDivisors.lean` |
| Section 2, Remark 2 (lines 165–167) | `IsDedekindDomain.exists_prod_nonPrincipal_prime_of_isMaximalPrincipalDivisor`, `IsDedekindDomain.principalDivisorCount_eq_one_of_forall_isPrincipalIdealDivisor_eq_top`, `QuadraticExamples.quad10_example1` | `IdealDivisors.lean`, `QuadraticExamplesSmall.lean` |
| Section 2, Remark 3 (lines 169–171) | `Ideal.dvd_and_eq_span_of_span_pair_eq_span_mul` | `IdealDivisors.lean` |
| Section 2, Example 1 ($\mathbb{Q}(\sqrt{10})$, lines 175–183) | `QuadraticExamples.quad10_example1`, `QuadraticExamples.classNumber_quad10`, `QuadraticExamples.isCyclic_classGroup_quad10` | `QuadraticExamplesSmall.lean` |
| Section 2, Example 2 ($\mathbb{Q}(\sqrt{195})$, lines 188–204) | `QuadraticExamples.discr_quad195`, `QuadraticExamples.quad195_example2`, `QuadraticExamples.classGroup_quad195_equiv`, `QuadraticExamples.classNumber_quad195` | `QuadraticExamplesSmall.lean` |
| Section 2, Example 3 ($\mathbb{Q}(\sqrt{219})$, lines 206–258) | `QuadraticExamples.quad219_example3`, `QuadraticExamples.classGroup_quad219_equiv`, `QuadraticExamples.classNumber_quad219`, `QuadraticExamples.isCyclic_classGroup_quad219` | `QuadraticExamplesLarge.lean` |
| Section 3, Theorem 2 (lines 266–292) | `AddCommGroup.zeroSumMultCount_eq_character_sum_fintype`, `AddCommGroup.zeroSumMultCount_eq_character_sum_finite`, `AddCommGroup.zeroSumMultCount_eq_character_sum`, `CommGroup.oneProdMultCount_eq_character_sum`, `CommGroup.oneProdMultCount_eq_character_sum_fin` | `ZeroSumCount.lean` |
| Section 3, Corollary 1 (lines 295–301) | `Ideal.principalDivisorCount_prod_pow_eq_character_sum`, `Ideal.commonPrincipalDivisorCount_span_pair_eq_character_sum`, `NumberField.RingOfIntegers.principalDivisorCount_span_eq_character_sum`, `NumberField.RingOfIntegers.principalDivisorCount_span_eq_addChar_sum` | `PrincipalDivisorFormula.lean` |
| Section 3, Corollary 2 (lines 307–321) | `Ideal.principalDivisorCount_prod_pow_of_isPrincipalIdealRing`, `Ideal.principalDivisorCount_span_int_eq_card_divisors`, `NumberField.RingOfIntegers.principalDivisorCount_span_of_isPrincipalIdealRing` | `PrincipalDivisorFormula.lean` |
| Section 3, Irreducibility Lemma (lines 328–330) | `IsDedekindDomain.irreducible_of_principalDivisorCount_span_eq_two`, `IsDedekindDomain.irreducible_iff_ne_zero_and_principalDivisorCount_span_eq_two`, `NumberField.RingOfIntegers.irreducible_of_principalDivisorCount_span_eq_two`, `NumberField.RingOfIntegers.irreducible_iff_principalDivisorENatCount_span_eq_two` | `PrincipalDivisorFormula.lean` |
| Section 3, Two-/Three-Factor Example (lines 335–345) | `IsDedekindDomain.irreducible_of_span_eq_mul_two_nonPrincipal_prime`, `IsDedekindDomain.irreducible_of_span_eq_mul_three_nonPrincipal_prime` | `PrincipalDivisorFormula.lean` |
| Section 3, Four-Factor Failure & $\mathbb{Q}(\sqrt{399})$ (lines 347–354) | `IsDedekindDomain.not_irreducible_of_span_eq_mul_four_with_principal_pair`, `QuadraticExamples.quad219_example3` (valid witness), `QuadraticExamples.quad399_erratum_disproof` (disproof of printed $\mathbb{Q}(\sqrt{399})$ identities; see `## Formalization Notes`) | `PrincipalDivisorFormula.lean`, `QuadraticExamplesLarge.lean` |

## Building

```bash
lake build
```
