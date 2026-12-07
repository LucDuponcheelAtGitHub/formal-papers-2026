# Computing lower expectations with respect to total variation distance and chi-squared divergence balls

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`)
of Jasper De Bock, *"Computing lower expectations with respect to total variation distance and
chi-squared divergence balls"* (`arXiv:2605.30091`, `arXiv math.PR (2026)`).

## Source & Attribution

- **Title**: *Computing lower expectations with respect to total variation distance and chi-squared divergence balls*
- **Author(s)**: Jasper De Bock
- **Copyright**: Copyright © 2026 Jasper De Bock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30091 (`arXiv:2605.30091v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, proposition, lemma, theorem, and specialization in Sections 2–4 and
Appendices A–B of `arXiv:2605.30091` (`lowerexpectations.tex`) is formalized completely with zero
`sorry`s and standard Lean/Mathlib axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- Finite-space expectations, lower expectations, divergence balls, compactness of the probability
  simplex, monotone enumeration (`Tuple.sort`), and Abel summation (`Setting.lean`).
- Total variation balls (`ProbabilityTheory.tvAmbiguitySet` / `ProbabilityTheory.finTvDist`,
  bridged to `MeasureTheory.tvDist`), risk-measure equivalence, cutoff index, extremal distribution
  $q_{\mathrm{TV}}$, closed-form lower expectation theorem, and
  non-degenerate finite witnesses (`TotalVariation.lean`).
- Finite Pearson $\chi^2$-divergence (bridged to `InformationTheory.chiSqDiv`), $\chi^2$-balls,
  prefix sets $\mathcal{Q}_k$ and convexity, prefix moments,
  critical radii $\delta_k$ in `WithTop ℝ`, Cauchy–Schwarz characterization and uniqueness, and antitone ordering of critical radii (`ChiSqFoundations.lean`).
- $\chi^2$ cutoff index, mass-transfer lemma, maximal-support lemma, closed-form lower expectation theorem
  (`\label{thm:lowerexpectationchi2}`, Eq. `\label{eq:lowerexpectationchi2}`), closed-form
  specializations for $|\mathcal{X}| = 3$ (Eq. `\label{eq:lowerexpectationchi2three}`) and
  $|\mathcal{X}| = 2$ (Eq. `\label{eq:lowerexpectationchi2two}`), and concrete finite witnesses on
  `Fin 2`, `Fin 3`, and `Fin 4` (`ChiSquared.lean`).

## Section-to-Module Mapping

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (General setting) | [Setting.lean](Papers/arxiv_2605_30091/Setting.lean) | `expectation`, `lowerExpectation`, `divergenceBall`, `isCompact_isProbDist`, `sortedEquiv`, `abel_sum_nonneg` |
| Section 3, Theorem 1, Appendix A | [TotalVariation.lean](Papers/arxiv_2605_30091/TotalVariation.lean) | `tvBall`, `finTvDist_eq_half_measureTvDist`, `tvLowerExpectation`, `tvCutoffIndex`, `qTV`, `lowerExpectation_tv_eq_expectation_qTV`, `tvBall_witness_fin3` |
| Section 4, Proposition 1, Lemmas 1–2 | [ChiSqFoundations.lean](Papers/arxiv_2605_30091/ChiSqFoundations.lean) | `finChiSqDiv`, `finChiSqDiv_eq_toReal_measureChiSqDiv`, `chiSqBall`, `chiSqPrefixSet`, `convex_chiSqPrefixSet`, `minSetEndIndex`, `prefixMass`, `prefixMean`, `prefixVar`, `chiSqCritRadius`, `chiSqOptVec`, `lemma_lowerexpectationchi2`, `chiSqCritRadius_antitone` |
| Section 4 (`\label{thm:lowerexpectationchi2}`, Eqs. (3)–(4)), Appendix B | [ChiSquared.lean](Papers/arxiv_2605_30091/ChiSquared.lean) | `chiSqCutoffIndex`, `lemma_movemasschi2`, `lemma_maxsupportchi2`, `lowerExpectation_chiSq_eq`, `lowerExpectation_chiSq_card_three`, `lowerExpectation_chiSq_card_two`, `chiSqBall_witness_fin4` |
