# Classification of the Orbits of Three Quadratic Collatz-type Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Xuda Ye, *Classification of the Orbits of Three Quadratic Collatz-type Maps* (`arXiv:2610.10660`).

## Source & Attribution

- **Title**: *Classification of the Orbits of Three Quadratic Collatz-type Maps*
- **Author(s)**: Xuda Ye
- **Copyright**: Copyright © 2026 Xuda Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.10660 (`arXiv:2610.10660v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and corollaries of Sections 1–5 of `arXiv:2610.10660`—including the full orbit classifications of $Q_-$, $Q_+$, and $S$ (Theorems 1–3), Table 1 of exceptional odd parts, the logarithmic counting bounds and Mersenne/Fermat divergence results (Corollary 1 (i)–(iv) and sharpness at $m \in \{1, 2\}$), the elementary divisibility criterion for $Q_-$ (Theorem 4 and Sedaghat's conjectures), and the sieve density-zero theorem via primes $p \equiv 7 \pmod 8$—are verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external mathematical axioms and zero `sorry`s.

In particular, the cited external Diophantine classification of Szalay (2002) for $2^a \pm 2^b + 1 = z^2$ (Lemma 4 of the paper, whose proof builds on elementary and Padé-approximant results of Beukers) is proved unconditionally under standard Lean axioms in `PaperLib.NumberTheory.Diophantine.SzalayTrinomial` and its supporting modules (`HalfIntegerPade`, `SzalaySmallExponent`, `TwoPowSeventeen`), so the formalization avoids taking Beukers's or Szalay's theorems as axioms. Section 6 (*Conclusion*) poses two open proof-theoretic questions rather than theorems and is left open without assumptions.

## Module Map

- `Papers/arxiv_2610_10660.lean` (`Papers.arxiv_2610_10660`): root module re-exporting all six formalization modules.
- `Papers/arxiv_2610_10660/Defs.lean`: maps $Q_-$, $Q_+$, $S$, forward orbits, `IsBoundedOrbit`, `oddPart`, unique binary decompositions (Eq. (3)), odd-step transitions (Lemma 1), terminal numbers, minimal-period cycles (Eq. (7)), exceptional odd-part predicate, and completing-the-square equivalence (Eq. (5)).
- `Papers/arxiv_2610_10660/OddOrbit.lean`: odd-term sequences $(y_r)_{r \ge 0}$ (Eq. (8)), divisibility invariance by `oddPart x₀`, orbit dichotomies (Lemma 2), concrete exceptional odd parts ($5$ for $Q_+$ and $11, 23, 181$ for $S$), and reduction of bounded non-terminal orbits to Eq. (4) (Lemma 3).
- `Papers/arxiv_2610_10660/KeyEquation.lean`: Szalay's trinomial classification (Lemma 4), complete solution of $k(2^j k + \varepsilon) = 2^m + \delta$ (Eq. (6) and Lemma 5 (i)–(ii)), modulo-$2^N$ bijectivity of $k \mapsto 2^j k^2 + k$, and `2`-adic descent stopping at $(1, 3, 4)$ (Remark 1).
- `Papers/arxiv_2610_10660/Classification.lean`: orbit classification theorems for $Q_-$, $Q_+$, and $S$ (Theorems 1–3), Table 1 characterization of exceptional odd parts, divergence of $x_0 = 13$ under $S$, logarithmic counts $(\log_2 X + 1)^2$ and $(\log_2 X + 3)^2$ of bounded initial values, and Mersenne/Fermat divergence with sharpness at $m \in \{1, 2\}$ (Corollary 1).
- `Papers/arxiv_2610_10660/Criterion.lean`: multiplicative order `ordTwo`, local prime-power $2$-adic valuation lifting and divisibility characterization (Theorem 4 and Eq. (9)), and elementary proofs of Sedaghat's conjectures without Szalay's theorem.
- `Papers/arxiv_2610_10660/CriterionDensity.lean`: Euler's criterion and quadratic reciprocity for $p \equiv 7 \pmod 8$, inclusion--exclusion sieve estimate (Eq. (10)), divergence of $\sum_{p \equiv 7 \pmod 8} 1/p$, natural density $0$ (`ProbabilityTheory.HasAsymptoticDensity` via `PaperLib.Probability.Exchangeability.AsymptoticDensity`) of bounded initial values under $Q_-$, and arithmetic obstructions for $Q_+$ and $S$.
- `## Formalization Notes`: source-verification record (`None.`).

### Supporting `PaperLib` Modules

- `PaperLib.NumberTheory.Diophantine.SzalaySmallExponent`: complete classification of $2^n - 31 = x^2$ and $2^n - 127 = x^2$.
- `PaperLib.NumberTheory.Diophantine.TwoPowSeventeen`: complete classification of $2^n + 17 = x^2$.
- `PaperLib.NumberTheory.Diophantine.HalfIntegerPade`: off-diagonal half-integer Padé approximants to $(1 - 4X)^{1/2}$, `2`-adic congruence and valuation bounds, and archimedean height estimates.
- `PaperLib.NumberTheory.Diophantine.SzalayTrinomial`: unconditional classification of positive-integer solutions to $2^a \pm 2^b + 1 = z^2$ (Szalay 2002).
- `PaperLib.Probability.Exchangeability.AsymptoticDensity`: canonical natural density `ProbabilityTheory.HasAsymptoticDensity`.

## Source Correspondence

| Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Maps $Q_-, Q_+, S$, Eq. (1)–(3), (5), (7) | `qMinus`, `qPlus`, `symMap`, `existsUnique_decomp_*`, `key_eq_iff_square_eq` | `Defs` |
| Lemma 1 (`lem: odd step`) | `qMinus_odd_step`, `qPlus_odd_step`, `symMap_odd_step` | `Defs` |
| Lemma 2 (`lem: orbit`), Eq. (8) | `oddPart_dvd_qMinus_iterate`, `oddPart_dvd_qPlus_iterate`, `*_orbit_dichotomy` | `OddOrbit` |
| Lemma 3 (`lem: reduction`) | `qMinus_reduction`, `qPlus_reduction`, `symMap_reduction` | `OddOrbit` |
| Lemma 4 (`lem: szalay`) | `szalay_add_eq_sq_iff`, `szalay_sub_eq_sq_iff` | `KeyEquation` |
| Eq. (6), Lemma 5 (`lem: key`) | `key_equation_solutions_hold`, `key_equation_iff`, `not_exists_key_equation_plus`, `key_equation_minus_iff` | `KeyEquation` |
| Remark 1 (`rem: descent`) | `bijective_two_pow_mul_sq_add_zmod`, `exists_odd_modEq_two_pow_mul_sq_add`, `descent_step_minus`, `descent_stops_at_one_three_four` | `KeyEquation` |
| Theorem 1 (`thm: minus`) | `qMinus_classification`, `isBoundedOrbit_qMinus_iff` | `Classification` |
| Theorem 2 (`thm: plus`) | `qPlus_classification`, `isBoundedOrbit_qPlus_iff` | `Classification` |
| Theorem 3 (`thm: S`), $x_0 = 13$ | `symMap_classification`, `isBoundedOrbit_symMap_iff`, `symMap_thirteen_tendsto_atTop` | `Classification` |
| Table 1 (`tab: maps`) | `not_isExceptionalOddPart_qMinus`, `isExceptionalOddPart_qPlus_iff`, `isExceptionalOddPart_symMap_iff` | `Classification` |
| Corollary 1 (`cor: bounded`) (i)–(iv) | `qMinus_bounded_ncard_le`, `qPlus_bounded_ncard_le`, `symMap_bounded_ncard_le`, `qMinus_tendsto_atTop_of_contains_two_pow_sub_one`, `qPlus_tendsto_atTop_of_contains_two_pow_add_one` | `Classification` |
| Sharpness at $m \in \{1, 2\}$ | `qMinus_two_pow_sub_one_small_bounded`, `qPlus_two_pow_add_one_small_bounded`, `symMap_two_pow_pm_one_reaches_zero` | `Classification` |
| Theorem 4 (`thm: criterion`), Eq. (9) | `qMinus_tendsto_atTop_of_odd_not_dvd_two_pow_add_one`, `prime_pow_dvd_two_pow_add_one_iff_padicValNat`, `dvd_two_pow_add_one_iff_exists_padicValNat_ordTwo` | `Criterion` |
| Sedaghat Conjectures 3 & 4 | `qMinus_tendsto_atTop_of_contains_two_pow_sub_one_elementary`, `qMinus_seven_tendsto_atTop`, `exists_unbounded_orbit_qMinus` | `Criterion` |
| Eq. (10), density $0$ for $Q_-$ | `sieve_Icc_card_sub_mul_prod_le`, `tendsto_sum_inv_primesMod_eight_seven_atTop`, `qMinus_bounded_density_zero`, `hasAsymptoticDensity_isBoundedOrbit_qMinus_zero` | `CriterionDensity` |
| Obstructions for $Q_+$ and $S$ | `dvd_two_pow_ordTwo_sub_one`, `not_exists_odd_not_dvd_two_pow_sub_one`, `oddPart_dvd_terminal_of_isBoundedOrbit_qPlus`, `not_dvd_symMap_of_odd` | `CriterionDensity` |

## Related formalizations

- **xuda-ye-math/Collatz (Lean 4 formalization by Xuda Ye)** ([https://github.com/xuda-ye-math/Collatz](https://github.com/xuda-ye-math/Collatz)) — Author's original Lean 4 / Mathlib formalization accompanying arXiv:2610.10660 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
