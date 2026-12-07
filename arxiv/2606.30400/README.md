# Formalization of *What to Expect When You're Expecting* (`arXiv:2606.30400`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mark Whitmeyer's paper proving that the marginal degree of sums in dimension
$n \ge 2$ is $\sigma(n) = \lceil n / 2 \rceil$.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title:** What to Expect When You're Expecting
- **Author:** Mark Whitmeyer
- **Copyright:** Copyright © 2026 Mark Whitmeyer (retained under CC BY 4.0)
- **Source:** [https://arxiv.org/abs/2606.30400](https://arxiv.org/abs/2606.30400) (`arXiv:2606.30400v1`, dated 2026-06-29)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** As provided under the CC BY 4.0 license (Section 5, [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source work is offered without warranties of any kind.
- **Modifications & Non-Endorsement:** The Lean 4 modules in `Papers/arxiv_2606_30400/` and `Papers/arxiv_2606_30400.lean`, together with `README.md`, are an AI-generated formalization adapted from the source preprint. Mathematical definitions, theorems, and proofs were translated and formalized in Lean 4; no endorsement by or affiliation with the original author is implied.

## Scope & Foundations

Every definition, lemma, proposition, remark, and theorem in `expecting.tex` is formalized in Lean under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external theorem assumptions. All paper-specific declarations live in `namespace Papers.arxiv_2606_30400`.

- **General extended expectation infrastructure:** Extended expectations (`HasDefinedExtendedExpectation`, `extendedExpectation` in `EReal`) and Gordon Simons's two-variable marginal expectation theorem (`extendedExpectation_add_eq_of_identDistrib`), together with its standard Cauchy sharpness witness (`exists_identDistrib_extendedExpectation_add_defined_and_not_defined`), are developed in `PaperLib.Probability.ExtendedExpectation.Basic`.
- **Totally skewed `1`-stable realization:** Multivariate `1`-stable characteristic functions are constructed from `TauCeti.Probability.stableMeasure` and verified via `Measure.ext_of_charFun` on `EuclideanSpace ℝ (Fin n)`. In `StableRealization.lean`, `exists_stableRealization_ne_sum` generalizes the statement of `prop:stable` slightly by omitting the unused auxiliary inequalities `2 \le n`, `1 \le k`, and `k < n`, since the realization holds for arbitrary `n, k : ℕ` under the stated support and logarithmic-projection hypotheses.
- **Multinomial shell counting:** Word shell cardinalities `card_wordSetOn` are evaluated via `Finset.card_multiPaletteVectors` from `PaperLib.Combinatorics.Multinomial.Deficient`.

## Section-to-Module Mapping

| Source section | Source item | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |:--- |
| Section 1 (`expecting.tex`, lines 48–55) | Definition 1 ($\sigma(n)$) | `Papers/arxiv_2606_30400/Defs.lean` | `IsSumExpectationDeterminedByMarginals`, `marginalDegreeOfSums` |
| Section 1.1 (`expecting.tex`, lines 67–127) | Lemma 1 (Simons) | `PaperLib/Probability/ExtendedExpectation/Basic.lean`, `Defs.lean` | `extendedExpectation_add_eq_of_identDistrib`, `simons_marginal_expectation` |
| Section 1.1 (`expecting.tex`, lines 128–130) | Remark 1 (Existence witness) | `PaperLib/Probability/ExtendedExpectation/Basic.lean`, `Defs.lean` | `exists_identDistrib_extendedExpectation_add_defined_and_not_defined`, `remark_existence_not_determined_by_marginals` |
| Section 1.1 (`expecting.tex`, lines 132–140) | Lemma 2 (Upper bound) | `Papers/arxiv_2606_30400/Defs.lean` | `isSumExpectationDeterminedByMarginals_ceil_half`, `marginalDegreeOfSums_le_ceil_half`, `marginalDegreeOfSums_le_natCeil` |
| Section 1.2 (`expecting.tex`, lines 169–282) | Lemma (`lem:finex`) | `Papers/arxiv_2606_30400/FiniteExtension.lean` | `exists_weights_finex` |
| Section 1.2 (`expecting.tex`, lines 284–304) | Lemma (`lem:anomaly`) | `Papers/arxiv_2606_30400/FiniteExtension.lean` | `sum_mul_coeffD_eq`, `sum_mul_coeffD_ne_zero` |
| Section 1.3 (`expecting.tex`, lines 326–365) | Proposition (`prop:stable`) | `Papers/arxiv_2606_30400/StableRealization.lean` | `exists_stableRealization_ne_sum`, `exists_stableRealization_integral_sum_ne` |
| Section 1.4 (`expecting.tex`, lines 369–412) | Lemma (Odd lower bound) | `Papers/arxiv_2606_30400/LowerBound.lean` | `exists_odd_counterexample`, `not_isSumExpectationDeterminedByMarginals_two_mul_add_one`, `odd_lower_bound` |
| Section 1.4 (`expecting.tex`, lines 414–420) | Lemma (Even lower bound) | `Papers/arxiv_2606_30400/LowerBound.lean` | `exists_even_counterexample`, `not_isSumExpectationDeterminedByMarginals_two_mul_add_two`, `even_lower_bound` |
| Section 1 & 1.4 (`expecting.tex`, lines 57–59, 422–428) | Theorem 1 ($\sigma(n) = \lceil n / 2 \rceil$) | `Papers/arxiv_2606_30400/Defs.lean`, `LowerBound.lean` | `marginalDegreeOfSums_eq_ceil_half`, `marginalDegreeOfSums_eq_natCeil`, `isSumExpectationDeterminedByMarginals_iff`, `marginalDegreeOfSums_two`, `marginalDegreeOfSums_three`, `marginalDegreeOfSums_four` |
