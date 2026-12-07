# Cullen and Woodall Numbers in Padovan and Perrin Sequences (`arXiv:2605.23084v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Herbert Batte, Eric F. Bravo, and Florian Luca**, *Cullen and Woodall numbers in Padovan and Perrin sequences* (`arXiv:2605.23084v1`, 2026-05-21).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Cullen and Woodall numbers in Padovan and Perrin sequences*
- **Author(s)**: Herbert Batte, Eric F. Bravo, Florian Luca
- **Copyright**: Copyright © 2026 Herbert Batte, Eric F. Bravo, Florian Luca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23084 (`arXiv:2605.23084v1`, submitted 2026-05-21); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers/arxiv_2605_23084/` reside inside `namespace Papers.arxiv_2605_23084`:

- **Sequences, algebraic identities, and $2$-adic analysis**: sequence definitions (`cullen`, `woodall`, `padovan`, `perrin`, and their Mathlib `LinearRecurrence` linkage `padovanRecurrence`), cubic plastic-field and Weil-height identities (`PlasticField`, `PlasticLogBounds`), Binet formulas (`perrin_binet`, `padovan_binet`), exponential growth inequalities (`padovan_ge_plasticAlpha_zpow`, `perrin_sub_one_gt_plasticAlpha_pow`), addition and index-shifting identities (`padovan_add_eq`, `perrin_add_eq`, `perrin_doubling_pos`, `perrin_doubling_neg`, `recurrence_shift_sub`, `recurrence_shift_add`), $2$-adic valuation formulas for $P_n$ and $R_n$ (`padicValNat_padovan`, `padicValNat_perrin`, `emultiplicity_two_perrin`), Bravo–Irmak dyadic shift congruences (`padovan_shift_mod_pow_two`, `perrin_shift_mod_pow_two`), complete $2$-adic characterizations and exceptional-class bounds for $P_n + 1$ and $R_n - 1$ (`padicValNat_padovan_add_one`, `padicValNat_padovan_add_one_le_of_mod_50`, `padicValNat_perrin_sub_one`, `padicValNat_perrin_sub_one_le_of_mod_5_or_10`), and finite modular search verifications.
- **Linear-forms bounds and main classification theorems**: the absolute upper bounds on $m$ in Lemma 3.1 (`padovan_eq_woodall_m_lt`) and Lemma 4.1 (`perrin_eq_cullen_m_lt`, using `PaperLib.Real.laurentMignotteNesterenko_two_logs` in the linearly dependent $m = 2^k$ subcase and Matveev's three-logarithms lower bound in the three-logarithm case), together with Theorem 1.1 (`isWoodallInt_padovan_iff`, `padovan_eq_woodall_iff`, `woodall_in_padovan_set`), Corollary 1.2 (`woodall_prime_in_padovan_iff`, `woodall_primes_in_padovan_set`), Theorem 1.3 (`isCullenInt_perrin_iff`, `perrin_eq_cullen_iff`, `cullen_in_perrin_set`), and Corollary 1.4 (`cullen_prime_in_perrin_iff`, `cullen_primes_in_perrin_set`).

## Axioms

All modules depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with a single `PaperLib` megatheorem:

- `PaperLib.Complex.matveev_three_logs` (Matveev 2000, Theorem 2.1 for linear forms in three logarithms of algebraic numbers; cited as Theorem 2.18 in the paper), used via `PaperLib.Real.matveev_three_logs` in Lemma 3.1 (`padovan_eq_woodall_m_lt`) and the odd-prime-factor branch of Lemma 4.1 (`perrin_eq_cullen_m_lt`). The $m = 2^k$ branch of Lemma 4.1 is discharged unconditionally under standard Lean axioms via `PaperLib.Real.laurentMignotteNesterenko_two_logs`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2605_23084.Sequences` | Cullen ($C_m = m \cdot 2^m + 1$) and Woodall ($W_m = m \cdot 2^m - 1$) numbers, bilateral Padovan and Perrin sequences, Mathlib `LinearRecurrence` bridge, and fast $O(\log n)$ modular companion-matrix exponentiation |
| `Papers.arxiv_2605_23084.PlasticField` | Irreducible characteristic polynomial $\phi(X) = X^3 - X - 1$, plastic number $\alpha$ and conjugate roots $\beta, \gamma$, Binet coefficients $c_x$, minimal primitive polynomial $23 X^3 - 23 X^2 + 6 X - 1$, cubic field $\mathbb{Q}(\alpha)$, and exact Weil heights $h(\alpha) = (\log \alpha)/3$, $h(c_\alpha) = (\log 23)/3$ |
| `Papers.arxiv_2605_23084.BinetAndShifts` | Binet formulas, growth bounds, addition formulas, doubling recurrences, and bilateral index-shifting identities |
| `Papers.arxiv_2605_23084.TwoAdicValuations` | Companion-matrix dyadic power congruences, shift congruences, and $2$-adic valuations of $P_n$ and $R_n$ |
| `Papers.arxiv_2605_23084.PlasticLogBounds` | Definition 2.17 Weil-height formula, Galois conjugation $\sigma : \mathbb{Q}(\alpha) \to_{\mathbb{Q}} \mathbb{C}$, $\mathbb{Q}$-linear independence and nonvanishing of logarithm forms, and rational threshold bounds |
| `Papers.arxiv_2605_23084.PadovanTwoAdic` | Proposition 2.12: exact $\nu_2(P_n + 1)$ for $n \not\equiv 50 \pmod{112}$, bound $\nu_2(P_n + 1) \le 56$ for $n \equiv 50 \pmod{112}$ with $n < 2.3 \times 10^{15}$, and Remark 2.13 |
| `Papers.arxiv_2605_23084.PerrinTwoAdic` | Proposition 2.14: exact $\nu_2(R_n - 1)$ for $n \not\equiv 5, 10 \pmod{14}$, bound $\nu_2(R_n - 1) \le 51$ for $n \equiv 5, 10 \pmod{14}$ with $n < 2.2 \times 10^{15}$, and Remark 2.15 |
| `Papers.arxiv_2605_23084.TheoremPadovanWoodall` | Lemma 3.1, $2$-adic reduction, finite search, Theorem 1.1, and Corollary 1.2 (Woodall numbers and primes in $\{P_n\}_{n \ge 0}$) |
| `Papers.arxiv_2605_23084.TheoremPerrinCullen` | Lemma 4.1, $2$-adic reduction, finite search, Theorem 1.3, and Corollary 1.4 (Cullen numbers and primes in $\{R_n\}_{n \ge 0}$) |
