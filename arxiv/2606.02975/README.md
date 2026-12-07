# Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chadaphorn Kodsueb, *Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$* (`arXiv:2606.02975`, 2026-06-02).

## Formalization Notes

The notes below record five minor statement discrepancies identified while formalizing Chadaphorn Kodsueb, *Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$* (`arXiv:2606.02975`, 2026-06-02). Each discrepancy is accompanied by a compiling Lean 4 counterexample on `GaussianInt` in `Papers/arxiv_2606_02975/Errata.lean` and an amended statement in the main modules.

### 1. Strict vs. Non-Strict Half-Norm Bound in Division (`Theorem 2.1.5`, lines 127–136)

- **Source statement**: Theorem 2.1.5 states that for any $\alpha, \beta \in \mathbb{Z}[i]$ with $\beta \ne 0$, there exist $\kappa, \rho \in \mathbb{Z}[i]$ such that $\alpha = \beta\kappa + \rho$ and $\mathcal{N}(\rho) < \frac{1}{2}\mathcal{N}(\beta)$.
- **Note**: As the proof on line 135 shows ($|\rho| \le \frac{\sqrt{2}}{2}|\beta|$), the sharp universal bound is non-strict: $\mathcal{N}(\rho) \le \frac{1}{2}\mathcal{N}(\beta)$. Equality $\mathcal{N}(\rho) = \frac{1}{2}\mathcal{N}(\beta) = 1$ is unavoidable whenever $(1 + i) \mid \beta$ and $(1 + i) \nmid \alpha$, for instance at $\alpha = 1$ and $\beta = 1 + i$ (where $\rho = 0$ would force $(1 + i) \mid 1$).
- **Counterexample and formalization**: `erratum_thm215_strict_half_norm_counterexample` and `erratum_thm215_two_mul_norm_lt_counterexample` (`Errata.lean`) prove that no $\kappa, \rho \in \mathbb{Z}[i]$ satisfy $1 = (1 + i)\kappa + \rho$ with $2\,\mathrm{Nm}(\rho) < \mathrm{Nm}(1 + i)$. `exists_mul_add_and_two_mul_norm_le` (`GaussianPreliminaries.lean`) formalizes the amended bound $2\,\mathrm{Nm}(\rho) \le \mathrm{Nm}(\beta)$, and `forall_exists_mul_add_two_mul_norm_lt_iff` proves that the strict inequality holds for all $\alpha$ if and only if $(1 + i) \nmid \beta$.

### 2. Unit Associates in the Classification of Gaussian Primes (`Theorem 2.3.7`, lines 237–245)

- **Source statement**: Theorem 2.3.7 lists all Gaussian primes as (1) $1 + i$, (2) rational primes $p \equiv 3 \pmod 4$, and (3) $\pi = a + bi$ and $\bar{\pi} = a - bi$ where $a^2 + b^2 = p \equiv 1 \pmod 4$; line 245 in the proof also writes $1 + i \not\sim 1 - i$.
- **Note**: Because $\mathbb{Z}[i]^\times = \{\pm 1, \pm i\}$, multiplying any Gaussian prime by a unit produces another Gaussian prime (for example, $1 - i = -i(1 + i)$ is associated to $1 + i$, and $-3 = (-1)\cdot 3$ is associated to $3$). Thus the three families classify Gaussian primes *up to unit associates*.
- **Counterexample and formalization**: `erratum_thm237_one_add_i_associated_one_sub_i`, `erratum_thm237_prime_associates_not_literal`, and `erratum_thm237_neg_three_prime_not_literal` (`Errata.lean`) verify that $1 + i \sim 1 - i$ and that $1 - i$ and $-3$ are Gaussian primes outside the literal un-associated list. `prime_iff_associated_classification` (`GaussianPreliminaries.lean`) formalizes the complete associate-invariant classification.

### 3. Pairwise Non-Associateness in the Chinese Remainder Decomposition (`Theorem 3.1`, line 267)

- **Source statement**: Theorem 3.1 assumes $\alpha = u\,\pi_1^{c_1}\cdots\pi_r^{c_r}$ where $u$ is a unit and $\pi_i$ are Gaussian primes satisfying $u \not\sim \pi_i$, and concludes $\mathbb{Z}[i] / (\alpha) \cong \mathbb{Z}[i] / (u) \times \prod_{i=1}^r \mathbb{Z}[i] / (\pi_i^{c_i})$.
- **Note**: The condition $u \not\sim \pi_i$ is automatic because a unit cannot be associated to a prime; the Chinese Remainder Theorem requires the prime factors $\pi_1, \dots, \pi_r$ to be *pairwise non-associated* ($\pi_i \not\sim \pi_j$ for $i \ne j$). Taking $u = 1$, $\pi_1 = 1 + i$, $\pi_2 = 1 - i$, and $c_1 = c_2 = 1$ gives $\alpha = 2$, where $\mathbb{Z}[i] / (2)$ has a nonzero nilpotent element $1 + i + (2)$ while $\mathbb{Z}[i]/(1) \times \mathbb{Z}[i]/(1+i) \times \mathbb{Z}[i]/(1-i)$ has no nonzero nilpotents.
- **Counterexample and formalization**: `erratum_thm31_crt_associated_primes_counterexample` (`Errata.lean`) proves that no ring isomorphism exists for $u = 1$, $\pi = ![1 + i, 1 - i]$, $c = ![1, 1]$. `quotientPrimePowRingEquiv` and `hasDiagonalMulTable_quotient_unit_mul_prod_iff` (`MainResults.lean`) formalize the decomposition under `Pairwise (fun i j ↦ ¬ Associated (π i) (π j))`.

### 4. Quotient Cardinality vs. Unit Order (`Remark 3.3`, lines 279–280)

- **Source statement**: Remark 3.3 states that if the order of the Gaussian integers modulo $\alpha$ is greater than or equal to $3$, then the multiplication table of $\mathbb{Z}[i] / (\alpha)$ does not have the diagonal condition.
- **Note**: For $\alpha = (1 + i)^2$, the quotient ring $\mathbb{Z}[i] / ((1 + i)^2)$ has cardinality $|\mathbb{Z}[i] / ((1 + i)^2)| = \mathcal{N}((1 + i)^2) = 4 \ge 3$, yet it satisfies the diagonal condition (every unit squares to $1$). The obstruction applies when the unit group contains an element of multiplicative order at least $3$ (or is cyclic of cardinality at least $3$).
- **Counterexample and formalization**: `erratum_rem33_quotient_card_ge_three_counterexample` (`Errata.lean`) exhibits $\alpha = (1 + i)^2$ with `3 ≤ quotientCard α` and `HasDiagonalMulTable (GaussianInt ⧸ Ideal.span {α})`. `not_hasDiagonalMulTable_of_three_le_orderOf_unit` and `not_hasDiagonalMulTable_of_isCyclic_units` (`DiagonalCondition.lean`) formalize the repaired unit-order obstructions used in Lemma 3.4 and Lemma 3.6.

### 5. Unit Associates and Unit Generators in the Main Classification (`Theorem 3.8`, line 308)

- **Source statement**: Theorem 3.8 states that the multiplication table of $\mathbb{Z}[i] / (\alpha)$ has the diagonal condition if and only if $\alpha = 1 + i$ or $\alpha = (1 + i)^2$.
- **Note**: Because $(\alpha) = (v\alpha)$ for every unit $v \in \mathbb{Z}[i]^\times = \{\pm 1, \pm i\}$, any non-unit associate of $1 + i$ or $(1 + i)^2$ (such as $\alpha_1 = 2 = -i(1 + i)^2$ or $\alpha_2 = 1 - i = -i(1 + i)$) generates the same ideal and therefore also satisfies the diagonal condition; furthermore, if $\alpha$ is a unit (such as $\alpha = 1$), $\mathbb{Z}[i] / (\alpha)$ is the trivial subsingleton ring and satisfies the diagonal condition vacuously.
- **Counterexample and formalization**: `erratum_thm38_nonunit_associates_counterexample` and `erratum_thm38_unit_quotient_counterexample` (`Errata.lean`) verify the diagonal condition for $\alpha_1 = 2$, $\alpha_2 = 1 - i$, and $u = 1$. `hasDiagonalMulTable_quotient_iff`, `hasDiagonalMulTable_quotient_iff_of_not_isUnit`, and `hasDiagonalMulTable_quotient_iff_mem_finset` (`MainResults.lean`) formalize the complete classification across all $\alpha \in \mathbb{Z}[i]$.

## Source & Attribution

- **Title**: *Diagonal Condition in Multiplication Table of $\mathbb{Z}[i] / (\alpha)$*
- **Author(s)**: Chadaphorn Kodsueb
- **Copyright**: Copyright © 2026 Chadaphorn Kodsueb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02975 (`arXiv:2606.02975v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, benchmarks, preliminaries, propositions, lemmas, and theorems in Sections 1–3 of `arXiv:2606.02975` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with Section 4 presenting open problems suggested for future work:

- **Diagonal and cube diagonal conditions (`Section 1`)**: A unital magma $(M, \cdot, 1)$ satisfies the diagonal multiplication table condition (`HasDiagonalMulTable M`) when $a \cdot b = 1$ implies $a = b$ (equivalently, in a commutative monoid, $u^2 = 1$ for every unit $u \in M^\times$). We formalize Chebolu's four-way equivalence (`Theorem 1.1`) and divisors-of-$24$ theorem for $\mathbb{Z} / n\mathbb{Z}$, Chebolu–Mayers's divisors-of-$12$ theorem for multivariable polynomial rings $(\mathbb{Z} / n\mathbb{Z})[x_i]_{i \in \sigma}$, Genzlinger–Lockridge's divisors-of-$4$-or-$6$ theorem for the multiplication cube of $\mathbb{Z} / n\mathbb{Z}$, and the failure of the diagonal condition in $\mathbb{Z}[i]$ itself (`Abstract`).
- **Gaussian integer arithmetic, cosets, and primes (`Section 2`)**: Divisibility and norm divisibility (`Theorem 2.1.4`), the sharp half-norm division bound $\mathcal{N}(\rho) \le \frac{1}{2}\mathcal{N}(\beta)$ (`Theorem 2.1.5`, together with the exact characterization $(1 + i) \nmid \beta$ for strict inequality), trivial factors, GCDs and coprimality, Euclid's lemma (`Theorem 2.1.7`), UFD prime-power factorization (`Remark 2.1.8`), congruence modulo $\alpha$ (`Remark 2.2.1`, `Lemma 2.2.3`), explicit coset representatives for $\mathbb{Z}[i] / (2 + 2i)$ (`Example 2.2.2`), multiplicativity and norm equality $|\mathbb{Z}[i] / (\alpha)| = \mathcal{N}(\alpha)$ (`Lemmas 2.2.4–2.2.6`, `Theorem 2.2.7`), and the classification of Gaussian primes up to unit associates (`Lemma 2.3.1`, `Theorems 2.3.2–2.3.7`).
- **Classification of $\mathbb{Z}[i] / (\alpha)$ (`Section 3`)**: The Chinese Remainder ring decomposition of $\mathbb{Z}[i] / (u \prod_i \pi_i^{c_i})$ (`Theorem 3.1`), the characterization for powers $(1 + i)^n$ (`Theorem 3.2`: holds iff $n \le 2$), failure for powers of inert primes $p \equiv 3 \pmod 4$ (`Lemma 3.4`, `Theorem 3.5`) and split primes $p = \pi\overline{\pi} \equiv 1 \pmod 4$ (`Lemma 3.6`, `Theorem 3.7`), and the complete classification of ideals $(\alpha)$ for which $\mathbb{Z}[i] / (\alpha)$ satisfies the diagonal condition (`Theorem 3.8`: precisely when $\alpha$ is a unit or is associated to $1 + i$ or $(1 + i)^2$, i.e., one of the $12$ elements $\{\pm 1, \pm i, \pm(1 + i), \pm(1 - i), \pm 2, \pm 2i\}$).

All declarations are isolated inside `namespace Papers.arxiv_2606_02975` and stated directly on canonical `Mathlib` types (`GaussianInt`, `Ideal.Quotient`, `ZMod`, `MvPolynomial`). Five minor statement discrepancies in the preprint are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2606_02975` (`Papers/arxiv_2606_02975.lean`) | All | Root module exporting all declarations in `Papers.arxiv_2606_02975` |
| `Papers.arxiv_2606_02975.DiagonalCondition` | Section 1, Remark 3.3 | `HasDiagonalMulTable`, `HasCubeDiagonalMulTable`, unit-order obstructions, `Theorem 1.1`, divisors of $24$, $12$, and $4 \mid n \lor 6 \mid n$ |
| `Papers.arxiv_2606_02975.GaussianPreliminaries` | Section 2 (2.1–2.3) | Norms, units, repaired division algorithm (`Theorem 2.1.5`), GCDs, UFD factorization, quotient cardinality (`Theorem 2.2.7`), and prime classification (`Theorem 2.3.7`) |
| `Papers.arxiv_2606_02975.MainResults` | Abstract, Section 3 | CRT ring decomposition (`Theorem 3.1`), powers of $1 + i$ (`Theorem 3.2`), inert/split prime powers (`Lemmas 3.4, 3.6`, `Theorems 3.5, 3.7`), and main classification (`Theorem 3.8`) |
| `Papers.arxiv_2606_02975.Errata` | Sections 2–3 | Compiling counterexamples on `GaussianInt` for the five statement discrepancies in `## Formalization Notes` |
