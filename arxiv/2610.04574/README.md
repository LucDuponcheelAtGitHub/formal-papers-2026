# Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices (`arXiv:2610.04574`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anna Yesypenko, *"Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices"* (`arXiv:2610.04574`, 2026), proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatized theorems.

## Source & Attribution

- **Title**: *Quasi-Optimal Randomized Recovery of $\mathcal{H}^2$ Matrices*
- **Author(s)**: Anna Yesypenko
- **Copyright**: Copyright © 2026 Anna Yesypenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.04574 (`arXiv:2610.04574v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

Every theorem in [`Papers/arxiv_2610_04574.lean`](Papers/arxiv_2610_04574/) and the companion complex random-matrix modules under `PaperLib/Probability/RandomMatrix/` depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled mathematical definitions, constructions, algorithms, lemmas, propositions, theorems, corollaries, and analytical remarks in `main_flat.tex` (Sections 1–4, the theoretical quadtree query bounds of Section 5.1, the two-subdomain Dirichlet-to-Neumann block-LDU Schur complement elimination and manufactured PDE validation of Section 5.2, Appendices A.1–A.3, and Appendix B) are formalized over unified real and complex scalar fields `[RCLike 𝕜]` (`𝕜 ∈ {ℝ, ℂ}`). Empirical benchmark plots, solver runtime tables, memory/storage timings, and computational experiments in Sections 5.1–5.3 as well as prose discussion in Sections 1 and 6 report numerical solver runs rather than proved mathematical theorems and are not formalized.

See `## Formalization Notes` for formalization notes status (`None.`).

## Paper Modules (`Papers.arxiv_2610_04574`)

| Module | Contents & Key Declarations | Source Correspondence (`main_flat.tex`) |
|---|---|---|
| [`MultilevelBase.lean`](Papers/arxiv_2610_04574/MultilevelBase.lean) | Matrix orthogonality (`IsOrthonormalCols`, `IsUnitaryMatrix`), masks (`maskMatrix`), coordinate index splits (`BoxSurvIdx`, `BoxResIdx`), and adaptive box tree infrastructure (`AdaptiveTree`, `LevelNear`, `levelPhysEquiv`, `physNearMask`) | Sec. 3 |
| [`Multilevel.lean`](Papers/arxiv_2610_04574/Multilevel.lean) | Nested basis hierarchy (`InIdx`, `NestedBases`), exact multilevel telescoping (`levelApprox`, `levelDiff`, `multilevel_telescope`), zero-`SS` completed block identities (`levelDiff_boxBlock_completed`, `levelDiff_coarsePair_completed`, `levelDiff_finePair_completed`), and stored representation (`StoredH2Coeffs`, `assembledH2`, `exactStoredH2Coeffs`) | Sec. 3 |
| [`MultilevelEquiv.lean`](Papers/arxiv_2610_04574/MultilevelEquiv.lean) | Equivalence of telescoping expansion and conventional interaction-list form (`LevelNear.interactionMask`, `GeneralBoxBases.interactionForm_eq_telescopingForm`, `assembledH2_exact_eq_interactionForm`) and cross-level Frobenius orthogonality (`pairwise_orthogonal_levelDiff`, `pairwise_orthogonal_levelZeroSSMatrix`, `frobenius_norm_sq_sub_assembledH2`) | Sec. 3, App. A.3, App. B.1 |
| [`MultilevelMatvec.lean`](Papers/arxiv_2610_04574/MultilevelMatvec.lean) | Boxwise three-pass matrix-vector product (`upwardInVec`, `upwardSurvVec`, `upwardResVec`, `interactionSurvVec`, `interactionResVec`, `interactionFineLeafVec`, `downwardPassVec`, `adaptiveTreeMatvec`) and exact equality `adaptiveTreeMatvec_eq_assembledH2_mulVec` | App. B |
| [`OneLevelDet.lean`](Papers/arxiv_2610_04574/OneLevelDet.lean) | Borel-measurable Moore–Penrose pseudoinverse (`measurable_matrix_pinv`), orthonormal nullspace/co-range extractors (`orthonormalNullCols`, `orthonormalRangeCols`), and truncated left singular-vector extractors with Eckart–Young tail optimality (`topLeftSingularCols`, `complLeftSingularCols`) | Sec. 2, App. A.1–A.2 |
| [`GaussianRange.lean`](Papers/arxiv_2610_04574/GaussianRange.lean) | Unified `[RCLike 𝕜]` Gaussian matrix ensemble (`stdGaussianFieldMatrix`), bi-unitary invariance, row-block splitting, orthogonal right-projection independence, fixed-matrix Frobenius moments, almost-sure full row rank, and Frobenius/operator-norm pseudoinverse second moments | App. A.1–A.2 |
| [`GaussianRangeEst.lean`](Papers/arxiv_2610_04574/GaussianRangeEst.lean) | Range-finding expectation bound (`integral_frobenius_norm_sq_one_sub_topLeftSingularCols_mul_le`), recovery factors (`gaussianRangeAlpha`, `oneLevelBetaFactor`), and uniform oversampling bounds under `p - 1 = γ k` (`oneLevelBetaFactor_le_of_sub_one_eq`) | App. A.1, Remark 4.5 |
| [`OneLevelSplit.lean`](Papers/arxiv_2610_04574/OneLevelSplit.lean) | One-level partition (`BoxPartition`), global split (`OneLevelBases`), admissible comparison class (`OneLevelClass`), optimal approximation error (`oneLevelOpt`), and rank/norm characterizations | Sec. 2 |
| [`OneLevelRecovery.lean`](Papers/arxiv_2610_04574/OneLevelRecovery.lean) | Algorithm 2 (`singleLevelRecovery`, `singleLevelCompletedApprox`), Borel measurability (`measurable_singleLevelRecovery`), and deterministic boxwise error decomposition (`boxRowErrSq`, `frobenius_norm_sq_sub_singleLevelCompletedApprox_le`) | Sec. 2, App. A.2 |
| [`OneLevel.lean`](Papers/arxiv_2610_04574/OneLevel.lean) | Gaussian column-splitting (`measurePreserving_mul_right_prod_stdGaussianFieldMatrix`), boxwise moment bounds (`integral_boxRowErrSq_le`), and Lemma 2.1 one-level quasi-optimality (`oneLevel_recovery_expected_frobenius_le`, `oneLevel_recovery_expected_frobenius_le_univ`) | Sec. 2, App. A.2 |
| [`CarriedRecovery.lean`](Papers/arxiv_2610_04574/CarriedRecovery.lean) | Levelwise bridge (`levelBoxPartition`, `applySingleLevelStep`, `measurable_applySingleLevelStep`), Algorithm 4 (`carriedMultilevelRecovery`), cross-level carried invariants (`carriedIncomingAt_Y_in`), terminal pseudoinverse perturbation (`carriedMultilevelRecovery_C_term_of_posDef`), and carried test co-isometry (`carriedBases_calV_coisometry`) | Sec. 4.2, App. B |
| [`QueryComplexity.lean`](Papers/arxiv_2610_04574/QueryComplexity.lean) | Levelwise dimensions (`levelBoxInDim`, `levelNearDim`, `levelMinSampleWidth`, `terminalSurvDim`), query counts (`resketchedForwardQueries`, `resketchedAdjointQueries`, `carriedQueryCount`), geometric bounds (`cGeom_adaptive_tree`, `cGeom_quadtree`, `cGeom_octree`), multilevel factor (`multilevelBeta`), and competitor projection (`incomingCore_mem_oneLevelClass`, `oneLevelOpt_incomingCore_le_h2Opt`) | Sec. 4.3–4.4 (`\label{subsec:recovery-complexity}`, Remark `\label{rem:geometry-query-counts}`), App. A.3 |
| [`ResketchedRecovery.lean`](Papers/arxiv_2610_04574/ResketchedRecovery.lean) | Algorithm 3 (`resketchedMultilevelRecovery`), exact Pythagorean level error decomposition (`frobenius_norm_sq_sub_resketchedMultilevelRecovery`), joint product Gaussian law (`resketchedSketchMeasure`), Theorem 4.3 (`resketched_recovery_expected_frobenius_le`), Corollary 4.4 (`cor_weak_admissibility_recovery`), Remark 4.5 (`resketched_recovery_expected_frobenius_le_uniform`), Section 5.1 quadtree bounds, and joint non-vacuity witness (`adaptiveDemo_resketched_joint`) | Sec. 4.1 & 4.4 (`\label{subsec:resketched-recovery}`, Remark 4.5), Sec. 5.1, App. A.3, App. B |
| [`DtNAndBounds.lean`](Papers/arxiv_2610_04574/DtNAndBounds.lean) | Two-subdomain Dirichlet-to-Neumann Schur complement (`schurDtN`), block-LDU factorization, linear-system equivalence, manufactured curved-interface PDE validation, and absorbed matvec storage (`StoredH2AbsorbedCoeffs`) | Sec. 5.2, App. B (Remark "Matvec storage") |

## Companion Reusable Random-Matrix Modules (`PaperLib/Probability/RandomMatrix/`)

In addition to the paper-specific development above, five paper-independent modules formalize complex Householder charts, Edelman smallest-eigenvalue tails, and proper complex Wishart/Gaussian inverse moments:

- `PaperLib/Probability/RandomMatrix/ComplexWishartChart.lean`: complex Cholesky chart, Jacobian, Bartlett decomposition, and Rayleigh characterization on the Hermitian positive-definite cone.
- `PaperLib/Probability/RandomMatrix/ComplexHouseholderChart.lean`: injective complex Householder–stereographic chart covering almost every positive-definite Hermitian matrix.
- `PaperLib/Probability/RandomMatrix/ComplexHouseholderJacobian.lean`: Fréchet derivative and exact real Jacobian of the complex Householder–stereographic chart.
- `PaperLib/Probability/RandomMatrix/ComplexWishartTail.lean`: Edelman marginal smallest-eigenvalue integral identity, lower-tail bounds, and inverse moment bound `𝔼[λ_min(W)⁻¹] ≤ e² (k + p) / (p (p + 1))`.
- `PaperLib/Probability/RandomMatrix/ComplexWishartMoments.lean`: `stdProperComplexGaussianMatrix` unitary invariance, independent row/column projections, Wishart law identification, exact inverse-Wishart Frobenius moments, operator-norm pseudoinverse second moments, and low-dimensional sharpness witnesses.
