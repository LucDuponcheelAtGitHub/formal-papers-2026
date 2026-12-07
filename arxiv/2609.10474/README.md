# MaxCut for $\mathrm{MTP}_2$ Covariances (`arXiv:2609.10474`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gleb Smirnov, *MaxCut for $\mathrm{MTP}_2$ Covariances* (`arXiv:2609.10474`, `main.tex`).

## Formalization Notes

None.

All definitions, lemmas, theorems, and corollaries in Gleb Smirnov, *MaxCut for $\mathrm{MTP}_2$ Covariances* (`arXiv:2609.10474`, `main.tex`) are mathematically accurate as stated and formalize directly without statement modifications.

## Source & Attribution

- **Title**: *MaxCut for $\mathrm{MTP}_2$ Covariances*
- **Author(s)**: Gleb Smirnov
- **Copyright**: Copyright © 2026 Gleb Smirnov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10474 (`arXiv:2609.10474v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and corollaries in Sections 1–4 of `arXiv:2609.10474` are formalized in Lean 4 (`v4.36.0`) and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. All paper-specific declarations and local instances reside inside `namespace Papers.arxiv_2609_10474` and are exported via `Papers/arxiv_2609_10474.lean`.

## Module & Section Correspondence

| Source Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2609_10474.*`) |
|:--- |:--- |:--- |
| **Section 1**: weighted cuts, $W$, $\mathrm{MaxCut}(G, w)$, and unweighted $K_n$ bounds | `Papers/arxiv_2609_10474/MaxCut.lean` | `cutWeight`, `totalEdgeWeight`, `maxCut`, `spinCutSet`, `neg_sum_upper_mul_spin_eq_two_mul_cutWeight_sub`, `maxCut_unitEdgeWeight`, `two_mul_floor_sq_div_four_sub_choose_le_half` |
| **Section 1** & **Section 3**: $\mathrm{MTP}_2$ and signed $\mathrm{MTP}_2$ laws, Karlin–Rinott marginalization, $C(X)$, discrete $2 \times 2$ fiber formula, flip invariance | `Papers/arxiv_2609_10474/Mtp2.lean` | `bitVal`, `coordRestrict`, `coordFlip`, `HasMtp2Law`, `HasSignedMtp2Law`, `isLogSupermodularMeasure_map_coordRestrict`, `HasMtp2Law.comp_embedding`, `HasSignedMtp2Law.comp_embedding`, `condCovCoords`, `avgAbsCondCovGiven`, `fullCondCovMatrix`, `fiberCondCovVal`, `condCovCoords_ae_eq_fiberCondCovVal`, `fullCondCovMatrix_coordFlip` |
| **Section 2**: Lemma 2.1, Lemma 2.2, Theorem 2.3, Remark 2.4 | `Papers/arxiv_2609_10474/Quantum.lean` | `projProb`, `condState`, `quantum_total_expectation`, `expectationValue_eq_sum_condState`, `pauliYJointProj`, `isProjectiveMeasurement_pauliYJointProj`, `pauliYOutcomeMeasure`, `integral_bitSpin_mul_pauliYOutcomeMeasure`, `IsPosLogSupermodular`, `pauliYCorrMatrix`, `basisFaceProj`, `pauliYCorrMatrix_nonneg`, `sum_pauliYCorrMatrix_le_two_mul_maxCut_sub`, `quantum_maxCut_inequality` |
| **Section 3**, Lemma 3.1, & **Section 1** Theorem 1.1, `\label{eq:average}` | `Papers/arxiv_2609_10474/MainTheorem.lean` | `mtp2SqrtState`, `isNormalizedState_mtp2SqrtState`, `isPosLogSupermodular_mtp2SqrtState_iff`, `twoQubitTableState`, `twoQubit_table_cov_le_pauliY`, `twoQubit_covariance_le_pauliY`, `fullCondCovMatrix_le_pauliYCorrMatrix`, `weighted_maxCut_fullCondCovMatrix_of_hasMtp2Law`, `weighted_maxCut_fullCondCovMatrix_of_hasSignedMtp2Law`, `sum_fullCondCovMatrix_le_half_of_hasMtp2Law`, `sum_fullCondCovMatrix_le_half_of_hasSignedMtp2Law`, `ferromagneticTripleMeasure`, `antiferromagneticTripleMeasure` |
| **Section 4**: average $t$-pinned covariance $\mathrm{avgCov}_{\mid t}(X)$ and Conjecture A of Allen, O'Donnell, and Zhou | `Papers/arxiv_2609_10474/CorrelationRounding.lean` | `avgCovGivenCard`, `avgCovGivenCard_eq_avg_powersetCard_add_two`, `sum_upper_subset_avgAbsCondCovGiven_le_half`, `avg_offDiag_subset_avgAbsCondCovGiven_le`, `avgCovGivenCard_le_one_div_add_one_of_hasSignedMtp2Law`, `avgCovGivenCard_le_one_div_add_one_of_hasMtp2Law`, `exists_avgCovGivenCard_le_of_hasSignedMtp2Law`, `allen_odonnell_zhou_conjecture_a_signed_mtp2`, `allen_odonnell_zhou_conjecture_a_mtp2`, `antiferromagneticQuadMeasure_conjecture_a_witness` |
