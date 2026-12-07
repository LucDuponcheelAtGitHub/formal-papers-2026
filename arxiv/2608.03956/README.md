# Formalization of *From Triangular Array Progression to Near-Log-Concave State Transitions* (`arXiv:2608.03956v6`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Levent Ali Mengütürk's preprint *From Triangular Array Progression to Near-Log-Concave State Transitions* (`arXiv:2608.03956v6`, `Triangular_Array_Progression.tex`). Every formalizable definition, lemma, proposition, theorem, corollary, and remark in Sections 1–4 is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

### Paper Modules (`namespace Papers.arxiv_2608_03956`)

- `Papers/arxiv-2608.03956.lean`: Top-level public entry module re-exporting all four submodules.
- [`Papers/arxiv-2608.03956/ArrayProgression.lean`](Papers/arxiv_2608_03956/ArrayProgression.lean): General triangular array progression, unimodality with diagonal mode, closed-form formulas for $\mathcal{T}$, log-concavity of the shifted sub-array $\tau$, row sums $2^n$, loopless multigraph degree-sequence realizability, polynomial decomposition, and scaled/probabilistic arrays $\mathcal{T}^{(y)}, \mathcal{T}^{(1)}$.
- [`Papers/arxiv-2608.03956/NearLogConcavity.lean`](Papers/arxiv_2608_03956/NearLogConcavity.lean): Near-log-concavity of degree $r$, log-concavity for $n \in \{2, 3, 4\}$ and degree-$1$ near-log-concavity for $n \ge 5$, log-concavity deviation measure $\Theta$, and asymptotic product ratios $\phi^{(y)}_n \to y^2 / 2$.
- [`Papers/arxiv-2608.03956/EntropyAndStochastic.lean`](Papers/arxiv_2608_03956/EntropyAndStochastic.lean): Diagonal mode and column suprema of $\mathcal{T}^{(1)}$, total nonnegativity of order $2$ ($\mathrm{TN}_2$) of the induced lower-triangular Toeplitz matrix, Shannon sums $\mathcal{S}^{(y,n)}$ and Shannon entropy $\mathcal{S}^{(1,n)}$, minimal threshold $n^* = 5$, and the Tychonoff-cube family $\mathcal{T}^{(1)}(\lambda) \in \mathcal{M}^{\infty}$.
- [`Papers/arxiv-2608.03956/AsymptoticDynamics.lean`](Papers/arxiv_2608_03956/AsymptoticDynamics.lean): Near-log-concave random variables and pushforward measures $\mu^{(n)}$, infinite product space $(\mathbf{D}^*, \mathcal{E}^*, \mu^*)$ with mutually independent coordinate projections, exact moments and convergent variance $59/16$ for $X^{(n)}$ and $X^{(n,q)}$, shifted variables $Z^{(n)} = n - X^{(n)} \xrightarrow{d} Z$, limiting family $(a + bz)/2^{z+c}$, and convergence of Shannon entropy $\mathcal{S}^{(1,n)}$.

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Combinatorics/Graph/DegreeSequence.lean`: Hakimi's multigraph degree-sequence realizability characterization (`Graph.IsMultigraphDegreeSeq`, `Graph.isMultigraphDegreeSeq_iff`).
- `PaperLib/Analysis/TotalPositivity/Toeplitz.lean`: Total nonnegativity of order $2$ ($\mathrm{TN}_2$) for infinite lower-triangular Toeplitz matrices (`Matrix.lowerTriangularToeplitz`, `Matrix.isTotallyNonnegOfOrder_two_lowerTriangularToeplitz_iff`).

## Theorem & Definition Correspondence

| Paper Reference (`Triangular_Array_Progression.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| General progression (Section 2, General Construct & Functional Relations) | `generalTriArray`, `generalTriArray_mode_at_diag`, `generalTriArray_isUnimodalFin` | `ArrayProgression` |
| Explicit algorithm & Equation (3) | `colStep`, `triArray`, `triArray_eq_closedForm`, `triRow_isUnimodalFin` | `ArrayProgression` |
| Sub-array $\tau$ (Lemma 2.2, Corollary 2.3, Proposition 2.4) | `subTriArray`, `subTriRow_isLogConcaveFin`, `subTriRow_isUnimodalFin`, `subTriArray_diag_eq` | `ArrayProgression` |
| Proposition 2.11 & Corollaries | `triRowSum_eq_two_pow`, `triRow_card_image_eq`, `sum_triRowSum_eq` | `ArrayProgression` |
| Corollary 2.12 (multigraph degree sequence) | `triRow_isMultigraphDegreeSeq` | `ArrayProgression` |
| Polynomial representation (Equation (5), Corollary 2.13) | `triPoly`, `devPoly`, `devPoly_natDegree_eq`, `devPoly_coeff_sum_eq_zero`, `devPoly_eval_one` | `ArrayProgression` |
| Scaled & probabilistic arrays $\mathcal{T}^{(y)}, \mathcal{T}^{(1)}$ (Equation (25)) | `scaledTriArray`, `probTriArray`, `probTriArray_sum_eq_one`, `probTriArray_closedForm` | `ArrayProgression` |
| Definition 2.5 | `IsNearLogConcaveFin`, `isNearLogConcaveFin_zero_iff`, `isNearLogConcaveFin_mono` | `NearLogConcavity` |
| Proposition 2.6 & Corollary 2.16 | `triRowReal_isLogConcaveFin_of_le_four`, `triRowReal_isNearLogConcaveFin_one`, `scaledTriRow_isNearLogConcaveFin_one` | `NearLogConcavity` |
| Equations (14)–(15), Proposition 2.8, Proposition 2.9, Proposition 2.21 | `logConcavityDevAt`, `logConcavityDev`, `logConcavityDev_eq_zero_iff`, `logConcavityDev_scaledTriRow_eq`, `tendsto_logConcavityDev_scaledTriRow` | `NearLogConcavity` |
| Proposition 2.10, Proposition 2.22 & Remark 2.23 | `triRowProd`, `triRowProdRatio`, `tendsto_triRowProdRatio`, `tendsto_scaledTriRowProdRatio`, `eventually_scaledTriRowProdRatio_lt_one`, `tendsto_scaledTriRowProdRatio_sqrt_two` | `NearLogConcavity` |
| Proposition 2.17, Remark 2.18 & Remark 3.1 | `probTriRow`, `probTriRow_isModeOfFin`, `probTriRow_isUnimodalFin`, `probTriArray_diag_eq_add`, `probTriArray_col_le_diag`, `probTriArray_isRightStochasticThreeChar` | `EntropyAndStochastic` |
| Normalized sub-array $\tau^{(1)}$ (Proposition 2.19) & $\mathrm{TN}_2$ Toeplitz (Remark 2.20) | `subProbTriArray`, `subProbTriRow_isLogConcaveFin`, `subProbTriArray_eq_lowerTriangularToeplitz`, `subProbTriColSeq_isLogConcaveSeq`, `subProbTriToeplitz_isTotallyNonnegOfOrder_two` | `EntropyAndStochastic` |
| Equation (30), Lemma 2.28, Lemma 2.29, Proposition 2.30 | `shannonSum`, `unscaledShannonSum`, `shannonEntropy`, `shannonSum_eq_unscaled`, `shannonEntropy_eq_unscaled`, `unscaledShannonSum_bounds`, `shannonSum_eq_shannonEntropy` | `EntropyAndStochastic` |
| Equation (34) & Proposition 2.31 | `thresholdRow_isLeast`, `IsRightStochasticThreeChar`, `tychonoffTransform`, `tychonoffTransform_zero`, `tychonoffTransform_isRightStochasticThreeChar` | `EntropyAndStochastic` |
| Definition 2.24, Proposition 2.25, Remark 2.26 | `IsNearLogConcaveRV`, `triPMF`, `triMeasure`, `triRV_isLogConcave_of_le_four`, `triRV_isNearLogConcave_one`, `triMeasure_isLogConcave_of_le_four`, `triMeasure_isNearLogConcave_one` | `AsymptoticDynamics` |
| Infinite product space $(\mathbf{D}^*, \mathcal{E}^*, \mu^*)$ (Remark 2.27) | `triSubtypePMF`, `muStar`, `muStar_isProbabilityMeasure`, `muStar_map_eval`, `muStar_iIndepFun` | `AsymptoticDynamics` |
| Equations (38), (40)–(42), Remark 3.2 (shifted $X^{(n,q)}$) | `triMoment`, `triVariance`, `shiftedTriMoment`, `shiftedTriVariance`, `triMoment_one_eq`, `triMoment_two_eq`, `triVariance_eq`, `shiftedTriVariance_eq`, `tendsto_triVariance`, `tendsto_shiftedTriVariance` | `AsymptoticDynamics` |
| Equations (43)–(46), entropy limit, Remark 3.3 (family $f(z;a,b,c)$) | `shiftedProb`, `limitFamilyProb`, `hasSum_limitFamilyProb`, `limitProb`, `limitPMF`, `hasSum_limitProb_one`, `hasSum_limitProb_two`, `limitVariance_eq`, `tendsto_shifted_expectation`, `tendsto_shifted_of_bounded`, `tendsto_shannonEntropy` | `AsymptoticDynamics` |

## Formalization Notes

The note below records a minor boundary discrepancy identified in the compiled LaTeX source `Triangular_Array_Progression.tex` (`arXiv:2608.03956v6`) during Lean 4 formalization, together with its mathematical repair and verified Lean witness.

### Upper endpoint of $\mathcal{I}_{|\mathbf{D}|}$ in Definition 2.24 (line 594)

- **Source statement**: Definition 2.24 (`Triangular_Array_Progression.tex`, line 594) writes $\mathcal{I}_{|\mathbf{D}|} = \{2, \dots, |\mathbf{D}|\}$ and requires $|\mathcal{I}_{|\mathbf{D}|}^{(r)}| = |\mathbf{D}| - r - 2$ with $P_X(d_{j-1}) P_X(d_{j+1}) \le P_X(d_j)^2$ for $j \in \mathcal{I}_{|\mathbf{D}|}^{(r)}$.
- **Discrepancy & witness**: At $j = |\mathbf{D}|$, the right neighbor $d_{j+1} = d_{|\mathbf{D}| + 1}$ falls outside $\mathbf{D} = \{d_1, \dots, d_{|\mathbf{D}|}\}$, and $|\{2, \dots, |\mathbf{D}|\}| = |\mathbf{D}| - 1$ rather than $|\mathbf{D}| - 2$. Proposition 2.25 (line 612) states the intended interior index set $\mathcal{I}_{|\mathbf{D}^{(n)}|} = \{2, \dots, |\mathbf{D}^{(n)}| - 1\}$.
- **Lean formalization**: `IsNearLogConcaveRV` uses the interior index set `interiorFinset n` ($\{2, \dots, |\mathbf{D}| - 1\}$), and `errata_nearLogConcaveRV_index_bound` in [`Papers/arxiv_2608_03956/AsymptoticDynamics.lean`](Papers/arxiv_2608_03956/AsymptoticDynamics.lean) verifies the cardinality contrast for $|\mathbf{D}| = 3$ (`n = 2`).

## Source & Attribution

- **Title**: *From Triangular Array Progression to Near-Log-Concave State Transitions*
- **Author**: Levent Ali Mengütürk
- **Identifier**: `arXiv:2608.03956v6` (<https://arxiv.org/abs/2608.03956>)
- **Original Copyright**: Copyright (c) 2026 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>). The source material is provided without warranties; see the CC BY 4.0 legal code for full terms.
- **Modifications**: Mathematical definitions, statements, and proofs from `Triangular_Array_Progression.tex` were translated and formalized in Lean 4. No endorsement by the original author is implied.
