# The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes (`arXiv:2609.09214v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pagdame Tiebekabe, *"The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes"*, `arXiv:2609.09214v1` (`math.GM`, submitted 2026-09-06, updated 2026-09-10).

## Formalization Notes

See `## Formalization Notes`.

## Source & Attribution

- **Title**: The Diophantine equation $p^{x}+6^{y}=z^{2n}$: a complete solution for half of the primes
- **Author**: Pagdame Tiebekabe (Department of Mathematics, University of Kara, Kara, Togo)
- **arXiv**: [arXiv:2609.09214v1](https://arxiv.org/abs/2609.09214) (`math.GM`)
- **Copyright**: © 2026 the author(s)
- **Source License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (`https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Adaptation Notice**: This Lean 4 formalization is an adapted work translating the mathematical definitions, lemmas, theorems, corollaries, examples, and open problems of `arXiv:2609.09214v1` into Lean 4. Provided without warranties; no endorsement by the original author is implied.

## Scope

This formalization covers Sections 1–8 of `arXiv:2609.09214v1` (Theorems 1.1, 1.3, 1.4, Corollary 1.2, Lemmas 2.1–2.6, Remark 3.1, sharpness examples in Table 1, computational identities in Section 7, and formal problem statements in Section 8, including Zsigmondy's theorem `exists_primitive_prime_divisor_pow_sub_one`, the Dirichlet and natural density results of Corollary 1.2, and the resolution of the exceptional prime $p = 13$ in Theorem 1.4).

## Module Structure & Source Mapping

All declarations live in `namespace Papers.«arxiv-2609.09214»` and are re-exported by [`Papers/arxiv-2609.09214.lean`](Papers/arxiv_2609_09214/).

| Module | Paper Section | Main Results |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2609_09214/Preliminaries.lean) | Section 2 (`\label{sec:prelim}`) | `legendreSym_six_eq_neg_one_iff`, `legendreSym_six_eq_one_iff` (Lemma 2.1), `mihailescu_catalan_int`, `no_catalan_with_base_six` (Theorem 2.2), `exists_primitive_prime_divisor_pow_sub_one` (Theorem 2.3), `five_dvd_three_pow_sub_two_pow` (Lemma 2.4), `no_consecutive_two_three_pow` (Lemma 2.5), `two_mul_six_pow_add_one_modEq_24` (Lemma 2.6) |
| [`RamanujanNagellType.lean`](Papers/arxiv_2609_09214/RamanujanNagellType.lean) | Section 3 (`\label{sec:rn}`) | `no_even_exp_ramanujan_nagell_six`, `no_odd_exp_ramanujan_nagell_six`, `ramanujan_nagell_six_exp_eq_one` (Theorem 1.3 / Theorem 3.1), `ramanujan_nagell_six_small_primes` |
| [`MainEquation.lean`](Papers/arxiv_2609_09214/MainEquation.lean) | Section 4 (`\label{sec:proof}`) | `even_y_reduction`, `odd_y_even_x_reduction`, `no_sol_of_y_eq_one` (§4.1), `unique_sol_of_y_even` (§4.2), `no_sol_of_y_odd_x_odd` (§4.3), `no_sol_of_y_odd_x_even` (§4.4), `main_theorem`, `main_theorem_iff` (Theorem 1.1), `prime_five_le_eq_six_branches` |
| [`DensityAndExceptional.lean`](Papers/arxiv_2609_09214/DensityAndExceptional.lean) | Corollary 1.2 (`\label{cor:density}`) & Section 5 (`\label{sec:13}`) | `negLegendreSixPrimesNoThirteen_subset_unsolvablePrimesEqTwo`, `hasDirichletDensity_negLegendreSixHeightOneSet_diff_thirteen`, `isLowerDirichletDensityBound_unsolvableHeightOneSet`, `hasNaturalDensity_negLegendreSixHeightOneSet_diff_thirteen`, `tendsto_primeCount_negLegendreSixHeightOneSet_diff_thirteen` (Corollary 1.2); `exceptional_prime_thirteen_unique`, `exceptional_prime_thirteen_iff` (Theorem 1.4) |
| [`SharpnessAndProblems.lean`](Papers/arxiv_2609_09214/SharpnessAndProblems.lean) | Sections 6–8 (`\label{sec:sharp}`, `\label{sec:comp}`, `\label{sec:open}`) | `sharpness_table_branches` (Table 1), `one_parameter_family_eq`, `one_parameter_family_primes`, `small_primes_solutions` (§6); `remark_rn_prime_values` (Remark 3.1), `computational_sixteen_identities` (§7); `OpenProblem8_1_ClassificationLegendreOne` through `OpenProblem8_5_GeneralTwoQ`, `openProblem8_2_implies_unique_sol_base_five` (§8) |
