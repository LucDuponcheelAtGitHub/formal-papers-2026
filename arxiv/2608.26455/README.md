# Formalization of `arXiv:2608.26455`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diego Marques, *"A Neighboring-Denominator Variant of the Erdős--Mahler
Conjecture"* (`arXiv:2608.26455`, submitted `2026-09-05`), inside namespace
`Papers.arxiv_2608_26455`.

## Formalization Notes

Source inspected: `05SET.tex` (`arXiv:2608.26455`, submitted `2026-09-05`).

None.

## Source & Attribution

- **Title**: *A Neighboring-Denominator Variant of the Erdős--Mahler Conjecture*
- **Author(s)**: Diego Marques
- **Copyright**: Copyright © 2026 Diego Marques (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26455 (`arXiv:2608.26455v2`, submitted `2026-09-05`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All compiled results in `05SET.tex` are formalized directly on
canonical Mathlib continued-fraction convergents `ξ.convergent n : ℚ`, `Nat.factoredNumbers`,
`Nat.smoothNumbers`, `padicValRat`, and `Liouville`, and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — using the proved rational
specialization of Kunrui Yu's $p$-adic linear forms in logarithms estimate in
`PaperLib.NumberTheory.DiophantineApproximation.YuPadicLogarithms`.

As in the source paper, the qualitative remark (Section 1, lines 97--99) noting that
$\log q_{n+1} \ge C q_n^c$ qualifies $\xi$ as an *exponential Liouville number of order*
$1 + \lceil 1/c \rceil$ follows directly from the formalized quantitative inequality
`main_theorem`; the exponential-Liouville terminology itself is not defined separately as a type.
The Section 1 construction (`exists_irrational_infinite_smooth_convergents`,
`exists_irrational_infinite_three_smooth_convergents`, and `main_theorem_nonvacuous`) verifies that
the theorem hypotheses are jointly inhabited by an irrational $\xi \in (0, 1)$ whose convergent
products $p_n q_n q_{n+1}$ are $3$-smooth along an infinite set of indices.

## Section-to-Module Mapping

| Source section (`05SET.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2.1 (`eq:det`, `eq:coprime`, `eq:approx`) | [`Papers/arxiv_2608_26455/ContinuedFractions.lean`](Papers/arxiv_2608_26455/ContinuedFractions.lean) | `convergent_det_eq`, `coprime_convergent_num_den`, `coprime_convergent_den_succ`, `abs_sub_convergent_pos`, `abs_sub_convergent_lt`, `abs_mul_den_sub_num_lt`, `two_le_convergent_den_of_two_le`, `three_le_convergent_den_succ_of_two_le`, `convergent_num_natAbs_le` |
| Section 2.2 (`lem:Yu-special`, `lem:smooth-congruence`) | [`Papers/arxiv_2608_26455/SmoothEstimates.lean`](Papers/arxiv_2608_26455/SmoothEstimates.lean) | `yu_padicValRat_prod_zpow_sub_one`, `smooth_congruence_log_le_nat`, `smooth_congruence_log_le` |
| Sections 1 & 3 (`thm:main`, polynomial growth, `Liouville ξ`) | [`Papers/arxiv_2608_26455/MainTheorem.lean`](Papers/arxiv_2608_26455/MainTheorem.lean) | `main_theorem`, `polynomial_growth_of_smooth_convergents` |
| Section 1 (non-vacuity construction, lines 109--120) | [`Papers/arxiv_2608_26455/NonVacuity.lean`](Papers/arxiv_2608_26455/NonVacuity.lean) | `irrational_log_three_div_log_two`, `dense_two_pow_div_three_pow`, `orderOf_two_zmod_three_pow`, `exists_two_pow_modEq_three_pow`, `smoothNumbers_four_eq_factoredNumbers`, `exists_irrational_infinite_smooth_convergents`, `exists_irrational_infinite_three_smooth_convergents`, `main_theorem_nonvacuous` |
| Umbrella module | [`Papers/arxiv_2608_26455.lean`](Papers/arxiv_2608_26455/) | Re-exports all four modules above |
