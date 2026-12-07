# Formalization of `arXiv:2601.21034`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Steven Brown's proof of Spence's formula via the reciprocity law for
Dedekind sums.

## Source & Attribution

- **Title**: *A proof of Spence's formula using the reciprocity law for Dedekind sums*
- **Author(s)**: Steven Brown
- **Copyright**: Copyright © 2026 Steven Brown (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2601.21034](https://arxiv.org/abs/2601.21034) (`arXiv:2601.21034v1`, `Spence_proof_Arxiv.tex`, submitted 2026-01-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint (translating definitions, statements, and proofs into Lean 4 and repairing a missing factor on the left-hand side of printed Equation (16)). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, and Theorem 1.1 (Spence's formula) from
`Spence_proof_Arxiv.tex` (`arXiv:2601.21034v1`, 2026-01-28) are
formalized inside `namespace Papers.arxiv_2601_21034` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). The main proof builds directly on `GaussSum.dedekindSum`
and `GaussSum.dedekindSum_reciprocity` from `PaperLib.NumberTheory.GaussSum.DedekindSum`.

## Formalization Notes

- **Radical vs. square-free core**: Throughout the source paper, $m$ is referred to as the
  "square-free part" of $n$, while the properties used in the proof ($\omega(m) = \omega(n)$,
  $\varphi(n)/n = \varphi(m)/m$, and $\sum_{d \mid n} \mu(d) d = (-1)^{\omega(m)}\varphi(m)$) are
  those of the radical $m = \mathrm{rad}(n) = \prod_{p \mid n,\, p \in \mathbb{P}} p$, formalized
  via Mathlib's `UniqueFactorizationMonoid.radical` (and characterized uniquely among square-free
  numbers sharing the prime factors of $n$ in
  `Papers.arxiv_2601_21034.eq_radical_of_squarefree_of_primeFactors` and
  `Papers.arxiv_2601_21034.spence_formula_of_squarefree_kernel`).
- **Printed Equation (16)**: At line 344 of `Spence_proof_Arxiv.tex`
  (`arXiv:2601.21034v1`, 2026-01-28), Equation (16) is printed as
  $\sum_{a \in \mathbb{U}(n)} \theta_n(a) = \frac{\varphi(n)}{n} \sum_{a \in \mathbb{U}(n)} a^2 - \sum_{a \in \mathbb{U}(n)} \nu_n(a) a$,
  omitting the factor $a$ in the left-hand side sum. Multiplying Proposition 3.1
  ($\theta_n(x) + \nu_n(x) = x \frac{\varphi(n)}{n}$, Equation (7))
  by $a$ and summing over $a \in \mathbb{U}(n)$ yields $\sum_{a \in \mathbb{U}(n)} \theta_n(a) a$ on
  the left-hand side (matching Equation (15) and the
  substitution at line 439). At $n = 3$ (which satisfies the standing assumption $n > 1$, witnessed
  by `Papers.arxiv_2601_21034.spence_standing_hypotheses_nonvacuous` and
  `Papers.arxiv_2601_21034.spence_general_hypotheses_nonvacuous`), $\mathbb{U}(3) = \{1, 2\}$,
  $\theta_3(1) = 1$, and $\theta_3(2) = 2$, so the unweighted left-hand side evaluates to
  $1 + 2 = 3$ whereas the right-hand side evaluates to
  $\frac{2}{3}(1^2 + 2^2) - (-\frac{1}{3} \cdot 1 - \frac{2}{3} \cdot 2) = 5$. This discrepancy is
  formalized in [`ErrataCounterexamples.lean`](Papers/arxiv_2601_21034/ErrataCounterexamples.lean) by
  `Papers.arxiv_2601_21034.not_literal_eq_main_at_three` and
  `Papers.arxiv_2601_21034.not_forall_literal_eq_main` under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`). The repaired weighted identity (with $\theta_n(a) \cdot a$, for
  all $n \ge 1$) is proved in [`SpenceFormula.lean`](Papers/arxiv_2601_21034/SpenceFormula.lean) as
  `Papers.arxiv_2601_21034.sum_coprimeResidues_thetaSum_mul` (verified at $n = 3$ in
  `Papers.arxiv_2601_21034.repaired_eq_main_at_three`), completing all downstream results including
  Theorem 1.1 (`Papers.arxiv_2601_21034.spence_formula` and
  `Papers.arxiv_2601_21034.spence_formula_general`).

## Module Overview

All public declarations below live in `namespace Papers.arxiv_2601_21034`:

| Section / Topic | Source References | Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Umbrella re-export | All | [`../arxiv_2601_21034.lean`](Papers/arxiv_2601_21034/) | Re-exports all six submodules |
| Core definitions & $\mathbb{U}(n)$ | Eqs. (2), (5)–(6), Def. of $S(n)$ | [`Defs.lean`](Papers/arxiv_2601_21034/Defs.lean) | `coprimeResidues`, `coprimeSeq`, `thetaSum`, `nuSum`, `spenceDedekindSum` |
| Prop. 3.1–3.5, Lem. 3.1 & Dedekind bridge | Prop. 3.1 (Eq. (7)), Prop. 3.2 (Eq. (8)), Lem. 3.1 (Eq. (9)), Prop. 3.3 (Eq. (10)), Prop. 3.4 (Eq. (11)), Prop. 3.5 (Eq. (12)) | [`BasicProperties.lean`](Papers/arxiv_2601_21034/BasicProperties.lean) | `thetaSum_add_nuSum`, `sum_coprimeResidues_eq`, `periodicBernoulli_one_eq_ite_int`, `periodicBernoulli_one_add_neg`, `sum_coprimeResidues_periodicBernoulli_div`, `sum_Icc_periodicBernoulli_one_mul_div`, `dedekindSum_eq_sum_Icc`, `dedekindSum_mul_pos` |
| Delange's gcd identity & sum (Prop. 3.6) | Prop. 3.6 (Eq. (13)), Eq. (14) | [`DelangeSum.lean`](Papers/arxiv_2601_21034/DelangeSum.lean) | `mul_gcd_div_eq_mul_gcd`, `sum_divisors_moebius_mul_gcd_div_sq`, `sum_divisors_moebius_mul_gcd_div_sq_real` |
| Radical identities & Eq. (15) | Sections 1–2, Eq. (15) | [`RadicalAndCounting.lean`](Papers/arxiv_2601_21034/RadicalAndCounting.lean) | `omega_radical`, `totient_div_radical`, `eq_radical_of_squarefree_of_primeFactors`, `thetaSum_natCast_eq_card`, `thetaSum_coprimeSeq`, `sum_coprimeSeq_mul_eq_sum_coprimeResidues_thetaSum`, `sum_divisors_moebius_mul` |
| Repaired Eq. (16), Eqs. (17)–(19) & Spence's formula (Thm. 1.1) | Eq. (16), Eqs. (17)–(19), Thm. 1.1 (Eq. (1)) | [`SpenceFormula.lean`](Papers/arxiv_2601_21034/SpenceFormula.lean) | `sum_coprimeResidues_thetaSum_mul`, `sum_coprimeResidues_one`, `sum_coprimeResidues_sq`, `sum_coprimeResidues_nuSum_mul`, `spenceDedekindSum_eq`, `spence_formula`, `spence_formula_real`, `spence_formula_of_squarefree_kernel`, `spence_formula_of_strictMono`, `spence_formula_general`, `spence_formula_general_real`, `spence_formula_two`..`twelve` |
| Equation (16) disproof & non-vacuity | Eq. (16) | [`ErrataCounterexamples.lean`](Papers/arxiv_2601_21034/ErrataCounterexamples.lean) | `not_literal_eq_main_at_three`, `not_forall_literal_eq_main`, `repaired_eq_main_at_three`, `spence_standing_hypotheses_nonvacuous`, `spence_general_hypotheses_nonvacuous` |
