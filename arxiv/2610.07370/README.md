# Optimal Codes for the Coverage Depth Problem and the Performance of Random Codes (`arXiv:2610.07370v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roee Gross, Yitzchak Grunbaum, Matteo Bertuzzo, Eitan Yaakobi, and
Alberto Ravagnani, *"Optimal Codes for the Coverage Depth Problem and the Performance of Random
Codes"* (`arXiv:2610.07370v1`), all placed inside `namespace Papers.arxiv_2610_07370` and exported
via [`Papers/arxiv-2610.07370.lean`](Papers/arxiv_2610_07370/).

All theorems in this formalization are proved completely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom or external axioms.
Every compiled definition, lemma, theorem, corollary, claim, and remark in
`main.tex` is formalized directly on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers; in particular, all cited Section 2 literature theorems (the MDS lower
bound and equality characterization, and the Bertuzzo et al. closed formulas for simplex and
Hamming codes) are proved from first principles under standard Lean axioms, and the Section 2 remark
beyond MDS range passes `InformationTheory.MDSConjecture` as an explicit hypothesis.

## Source & Attribution

- **Title**: *Optimal Codes for the Coverage Depth Problem and the Performance of Random Codes*
- **Author(s)**: Roee Gross, Yitzchak Grunbaum, Matteo Bertuzzo, Eitan Yaakobi, Alberto Ravagnani
- **Copyright**: Copyright © 2026 Roee Gross, Yitzchak Grunbaum, Matteo Bertuzzo, Eitan Yaakobi, Alberto Ravagnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07370 (`arXiv:2610.07370v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Scope |
|:--- |:--- |
| [`Papers/arxiv-2610.07370.lean`](Papers/arxiv_2610_07370/) | Umbrella module re-exporting all 12 submodules |
| [`Defs.lean`](Papers/arxiv_2610_07370/Defs.lean) | Abstract stopping times `coverageStoppingTime`, `subspaceStoppingTime`, expectations `coverageDepth`, `subspaceDepth`, `SpanningSupport`, Markov recurrences, quotient reduction `subspaceDepth_eq_coverageDepth_map_mkQ`, and outside conditioning `condOutsidePMF` |
| [`CodeDefs.lean`](Papers/arxiv_2610_07370/CodeDefs.lean) | Column distribution `colProbDist`, counts `zeroColCount`, `subspaceColCount`, `colDirCount`, generator-matrix depth `matrixCoverageDepth`, linear-code depth `codeCoverageDepth`, monomial invariance, and `optCoverageDepth` |
| [`GeneralFormula.lean`](Papers/arxiv_2610_07370/GeneralFormula.lean) | Maximal chains `FlagChain` / `TailFlagChain`, `dimension_increasing_prob`, chain probabilities `flagChainProb`, `coverageDepth_eq_sum_flagChain`, and chain marginals `chainMarginalProb` |
| [`SimplexOptimality.lean`](Papers/arxiv_2610_07370/SimplexOptimality.lean) | Chain-moment bound `chainMassMoment_ge_qBinom`, Jensen lower bound `simplex_lower_bound`, equality iff uniform projective lines (`coverageDepth_eq_simplex_lower_bound_iff`), Bertuzzo et al. simplex formula, and `optCoverageDepth_simplex` / `codeCoverageDepth_eq_opt_iff_simplex` |
| [`ReedMullerOptimality.lean`](Papers/arxiv_2610_07370/ReedMullerOptimality.lean) | Canonical generator matrix `rmGeneratorMatrix`, Section 3 closed form `codeCoverageDepth_reedMullerCode_one`, quotient-reduction optimality `matrixCoverageDepth_reedMuller_le`, and `optCoverageDepth_reedMuller` |
| [`MatroidLogConcave.lean`](Papers/arxiv_2610_07370/MatroidLogConcave.lean) | Truncated projective-geometry matroid `projTruncMatroid`, Lorentzian basis generating polynomial `projTruncBasisPoly`, exact `eval_one_projTruncBasisPoly_eq`, transitive `projGLAction`, and `projTruncBasisPoly_eval_le_one` |
| [`SpanningDuality.lean`](Papers/arxiv_2610_07370/SpanningDuality.lean) | Spanning/independent subset counts `spanningSubsetCount` and `indepSubsetCount`, spanning-independence duality `spanningSubsetCount_eq_indepSubsetCount_of_isParityCheckMatrix`, `indepSubsetCount_eq_eval_projTruncBasisPoly`, and `indepSubsetCount_le_simplexMatrix` |
| [`SubsetCoverage.lean`](Papers/arxiv_2610_07370/SubsetCoverage.lean) | Monotone subset stopping time `subsetStoppingTime`, Markov closed forms (`subsetExpectedTime_eq_sum`, `subsetExpectedTime_empty_eq_sub`), distinct-count tail `prob_stoppingDistinctCount_gt_empty`, conditional expectation `lintegral_cond_stoppingDistinctCount`, and `partialCouponCollector_expectation` |
| [`MDSBound.lean`](Papers/arxiv_2610_07370/MDSBound.lean) | MDS lower bound `mds_bound_le`, MDS equality characterization `codeCoverageDepth_eq_harmonic_iff_isMDS`, extended Reed–Solomon optimality `optCoverageDepth_eq_of_card_ge_sub_one`, and strict gap under `InformationTheory.MDSConjecture` |
| [`HammingOptimality.lean`](Papers/arxiv_2610_07370/HammingOptimality.lean) | Gruica et al. formula `matrixCoverageDepth_eq_sub_sum_spanningSubsetCount`, dual formula `matrixCoverageDepth_eq_sub_sum_indepSubsetCount`, Bertuzzo et al. Hamming formula `codeCoverageDepth_projectiveHammingCode`, `hamming_optimality_matrix`, and `optCoverageDepth_hamming` |
| [`RandomMatrixAnalytic.lean`](Papers/arxiv_2610_07370/RandomMatrixAnalytic.lean) | Full-rank matrix count `natCard_fullRankMatrices`, prefix rank decomposition `fullRankPrefixEquiv`, `randomExact_product_rewrite`, Weierstrass bound, auxiliary sequence `auxSm` limit `tendsto_auxSm`, and Euler–Maclaurin asymptotics `tendsto_constRate_harmonic_sub_log` |
| [`RandomCodes.lean`](Papers/arxiv_2610_07370/RandomCodes.lean) | Uniform ensemble `randomCodeCoverageDepth`, exact formulas `randomCodeCoverageDepth_eq_exact` and `randomCodeCoverageDepth_eq_product`, MDS gap `randomGap` and `randomGap_le_bound`, constant-rate bounds, and constant-redundancy bounds |

## Formalized Results

All symbols live in `namespace Papers.arxiv_2610_07370`:

- **Section 2 (Preliminaries, Optimal Problem, MDS & Closed Forms)**:
  - Problem 1 (`problem_1`): `optCoverageDepth`, `exists_code_eq_optCoverageDepth` (`CodeDefs.lean`)
  - Theorem `MDS_bound_thm`: `mds_bound_le`, `sum_range_div_sub_le_codeCoverageDepth`, `codeCoverageDepth_eq_harmonic_iff_isMDS`, `mds_lower_bound_optCoverageDepth` (`MDSBound.lean`)
  - Section 2 Remark ($q \ge n - 1$ & MDS conjecture): `optCoverageDepth_eq_of_card_ge_sub_one`, `optCoverageDepth_eq_iff_exists_isMDS`, `lt_optCoverageDepth_of_mdsConjecture`, `lt_optCoverageDepth_of_mdsConjecture_of_ringChar_ne_two` (`MDSBound.lean`)
  - Cited Simplex closed form (Bertuzzo et al., Theorem 3.1): `codeCoverageDepth_simplexCode_eq_bertuzzo` (`SimplexOptimality.lean`)
  - Cited Hamming closed form (Bertuzzo et al., Theorem 5.1): `codeCoverageDepth_projectiveHammingCode` (`HammingOptimality.lean`)
- **Section 3 (General Formula & First-Order Reed–Muller Closed Form)**:
  - Lemma `lem:dimension_increasing`: `dimension_increasing_prob` (`GeneralFormula.lean`)
  - Unlabelled Chain-Probability Corollary: `prob_inFlagChain_eq` (`GeneralFormula.lean`)
  - Theorem `thm:general_formula`: `coverageDepth_eq_sum_flagChain` (`GeneralFormula.lean`)
  - Column distribution and counts: `colProbDist`, `zeroColCount`, `subspaceColCount`, `subspaceMass_colProbDist` (`CodeDefs.lean`)
  - Unlabelled Reed–Muller Corollary: `matrixCoverageDepth_rmGeneratorMatrix`, `codeCoverageDepth_reedMullerCode_one` (`ReedMullerOptimality.lean`)
- **Section 4 (Optimality of the $q$-ary Simplex Code)**:
  - Lemma `lem:simplex_optimality`: `chainMassMoment_ge_qBinom` (`SimplexOptimality.lean`)
  - Theorem `thm:simplex_optimality`: `simplex_lower_bound`, `coverageDepth_eq_simplex_lower_bound_iff` (`SimplexOptimality.lean`)
  - Corollary `cor:simplex-unique-optimal-code`: `simplex_lower_bound_matrix`, `simplex_eq_iff_matrix`, `optCoverageDepth_simplex`, `codeCoverageDepth_eq_opt_iff_simplex` (`SimplexOptimality.lean`)
- **Section 5 (Optimality of First-Order $q$-ary Reed–Muller Codes)**:
  - Theorem `thm:reed_muller_optimality`: `matrixCoverageDepth_reedMuller_le`, `matrixCoverageDepth_reedMuller_le_of_isGeneratorMatrix`, `optCoverageDepth_reedMuller` (`ReedMullerOptimality.lean`)
- **Section 6 (Optimality of the $q$-ary Hamming Code)**:
  - Gruica et al. spanning formula: `matrixCoverageDepth_eq_sub_sum_spanningSubsetCount` (`HammingOptimality.lean`)
  - Spanning–independence duality lemma & dual formula: `spanningSubsetCount_eq_indepSubsetCount_of_isParityCheckMatrix` (`SpanningDuality.lean`), `matrixCoverageDepth_eq_sub_sum_indepSubsetCount` (`HammingOptimality.lean`)
  - Truncated projective-geometry matroid & polynomial count lemma: `projTruncMatroid`, `projTruncBasisPoly` (`MatroidLogConcave.lean`), `indepSubsetCount_eq_eval_projTruncBasisPoly`, `indepSubsetCount_le_simplexMatrix` (`SpanningDuality.lean`)
  - Theorem `th:Hamm`: `hamming_optimality_code`, `hamming_optimality_code_reindex`, `hamming_optimality_matrix`, `optCoverageDepth_hamming`, `optCoverageDepth_hamming_matrix` (`HammingOptimality.lean`)
- **Section 7 (Uniformly Random Codes)**:
  - Partial coupon-collector expectation: `partialCouponCollector_expectation`, `lintegral_cond_stoppingDistinctCount` (`SubsetCoverage.lean`)
  - Lemma `lem:random-exact` (`eq:random-exact` & `eq:random-exact-product`): `randomCodeCoverageDepth_eq_exact`, `randomCodeCoverageDepth_eq_product` (`RandomCodes.lean`)
  - Gap $\Delta_{n,k,q}$ and auxiliary sequence $S_m(q)$ (`claim:Sm`): `randomGap` (`RandomCodes.lean`), `auxSm`, `auxSm_succ`, `auxSm_le_sq`, `tendsto_auxSm` (`RandomMatrixAnalytic.lean`)
  - Lemma `lem:random-gap-bound`: `randomGap_le_bound` (`RandomCodes.lean`)
  - Theorem `thm:random-constant-rate`: `random_constantRate_gap_bound`, `random_constantRate_depth_bound`, `random_constantRate_log_bound` (`RandomCodes.lean`)
  - Theorem `thm:random-constant-redundancy`: `random_constantRedundancy_bound`, `random_constantRedundancy_isBigO` (`RandomCodes.lean`)

## Canonical Upstream Carriers Reused

- Linear codes, generator/parity-check matrices, dual codes, monomial equivalence, and reindexing: `TauCeti.LinearCode`, `Matrix.generatedBy`, `Matrix.checkedBy`, `TauCeti.IsMonomialEquivalent`, `TauCeti.reindex`
- Named code families & MDS results: `TauCeti.simplexCode`, `TauCeti.projectiveHammingCode`, `TauCeti.reedMullerCode`, `TauCeti.IsMDS`, `TauCeti.extendedReedSolomonCode`, `InformationTheory.MDSConjecture`
- Matroids, Lorentzian polynomials, subspace counts, Gaussian binomials, and Euler–Maclaurin estimates: `Matroid.projGeomMatroid`, `Matroid.truncation`, `Matroid.basisGenPoly`, `Matroid.isLorentzian_basisGenPoly`, `MvPolynomial.IsLorentzian.concaveOn_log_eval`, `qBinom`, `Submodule.card_finrank_eq`, `Asymptotics.abs_trapezoidal_sub_integral_sub_deriv_le_of_hasDerivAt`

## Verification

- Verified via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2610_07370'`, and `lake exe axioms --module 'Papers.arxiv_2610_07370'`.
- All declarations depend exclusively on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
