# Low-Rank Masking for Single-Server Matrix Multiplication (`arXiv:2609.18876v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, theorems, propositions, algorithms, and examples in
*Low-Rank Masking for Single-Server Matrix Multiplication* by Alejandro Cohen,
Rafael G. L. D'Oliveira, and Alex Sprintson (`arXiv:2609.18876v1`).

## Source & Attribution

- **Title**: *Low-Rank Masking for Single-Server Matrix Multiplication*
- **Author(s)**: Alejandro Cohen, Rafael G. L. D'Oliveira, Alex Sprintson
- **Copyright**: Copyright © 2026 Alejandro Cohen, Rafael G. L. D'Oliveira, Alex Sprintson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18876 (`arXiv:2609.18876v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2609.18876v1` (`main.tex`).
- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2609_18876`.

## Source Correspondence

| Source Item | Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Algorithm 1 | Section 2.1 | `Papers/arxiv_2609_18876/Protocol.lean` | `LowRankMaskingScheme`, `uploadLeft`, `uploadRight`, `serverCompute`, `decode`, `protocol_decode_eq_mul` |
| Theorem 1 | Section 2.1 | `Papers/arxiv_2609_18876/Protocol.lean` | `protocol_correct_and_complexity` |
| Example 1 | Section 2.1 | `Papers/arxiv_2609_18876/Protocol.lean` | `square_protocol_operation_counts` |
| Definition 1 | Section 2.2 | `Papers/arxiv_2609_18876/RankBallPosterior.lean` | `rankDist`, `rankBall`, `card_rankBall_eq` |
| Theorem 2 | Section 2.2 | `Papers/arxiv_2609_18876/RankBallPosterior.lean` | `posterior_lowRankBall_single`, `posterior_lowRankBall_pair`, `posterior_lowRankBall_pair_fullView` |
| Definition 2 | Section 2.3 | `Papers/arxiv_2609_18876/DifferentialPrivacyConverse.lean` | `EntryNeighbor`, `additiveMaskKernel`, `SatisfiesEntryApproxDP`, `satisfiesEntryApproxDP_iff_set`, `SatisfiesEntryPureDP` |
| Proposition 1 | Section 2.3 | `Papers/arxiv_2609_18876/DifferentialPrivacyConverse.lean` | `dp_delta_lower_bound`, `not_pureDP_of_rank_le` |
| Definition 3 | Section 2.4 | `Papers/arxiv_2609_18876/IndividualSecurityDefs.lean` | `SatisfiesIndividualSecurity`, `SatisfiesRowIndividualSecurity`, `SatisfiesColIndividualSecurity`, `satisfiesIndividualSecurity_iff_indepFun`, `satisfiesIndividualSecurity_iff_eq_prod` |
| Definition 4 | Section 2.4 | `Papers/arxiv_2609_18876/IndividualSecurityDefs.lean` | `SatisfiesApproxIndividualSecurity`, `SatisfiesApproxRowIndividualSecurity`, `SatisfiesApproxColIndividualSecurity`, `satisfiesApproxIndividualSecurity_zero_iff` |
| Theorem 3 | Section 2.4 | `Papers/arxiv_2609_18876/IndividualSecurity.lean` | `approxIndividualSecurity_lowRankFactors_rows`, `approxIndividualSecurity_lowRankBall_rows`, `approxIndividualSecurity_lowRankFactors_cols`, `approxIndividualSecurity_lowRankBall_cols` |
| Definition 5 | Section 2.5 | `Papers/arxiv_2609_18876/MaximalCorrelationDefs.lean` | `maxCorr`, `ProvidesSingleMaxCorrSecrecy`, `ProvidesMaxCorrSecrecy` |
| Theorem 4 | Section 2.5 | `Papers/arxiv_2609_18876/MaximalCorrelationUpper.lean` | `maxCorr_lowRankFactors`, `maxCorr_lowRankBall_le`, `maxCorr_single_le`, `maxCorr_pair_fullView_eq`, `providesSingleMaxCorrSecrecy_pow_neg`, `providesMaxCorrSecrecy_iff_single`, `providesMaxCorrSecrecy_pow_neg` |
| Theorem 5 (`\label{thm:converse}`, Eq. `\eqref{eq:lower}`) | Section 2.5 | `Papers/arxiv_2609_18876/MaximalCorrelationConverse.lean` | `maxCorr_transformedUpload_ge`, `maxCorr_transformedUpload_ge_half_pow`, `maxCorr_transformedFullView_ge` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2609_18876'
lake exe axioms --module 'Papers.arxiv_2609_18876'
```
