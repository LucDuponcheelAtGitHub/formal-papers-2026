# Discrete Concavity of Token-Graph Spectral Radii via Lorentzian Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Discrete Concavity of Token-Graph Spectral Radii via Lorentzian Semigroups*
- **Author(s)**: Weiqi Jiang
- **Copyright**: Copyright © 2026 Weiqi Jiang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25037 (`arXiv:2609.25037v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and endpoint remarks of `main.tex` (`arXiv:2609.25037v1`, dated August 23, 2026). All declarations in `Papers/arxiv_2609_25037/` live inside `namespace Papers.arxiv_2609_25037` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero axioms/megatheorems, and zero assumed open conjectures.

Graph, matrix, spectral, and Lorentzian-polynomial objects are built on canonical shared structures:
- `SimpleGraph`, `SimpleGraph.adjMatrix`, `SimpleGraph.degMatrix` (`Mathlib`)
- `SimpleGraph.signlessLapMatrix`, `SimpleGraph.signlessLapSpectralRadius`, `SimpleGraph.adjSpectralRadius`, `WeightedGraph.IsGraphWeight`, `Matrix.IsEntrywiseNonneg`, `Matrix.IsMetzler`, `Matrix.IsSymm.maxEigenvalue` (`PaperLib`)
- `Matrix.tendsto_ofFn_prod_exp_div_pow_mulVec` (`PaperLib.Analysis.BanachAlgebra.LieTrotter`)
- `IsUltraLogConcaveFin`, `MvPolynomial.IsLorentzian`, `MvPolynomial.HasDegBound`, `MvPolynomial.substLinear`, `MvPolynomial.boundedSymbol`, `MvPolynomial.IsLorentzian.map_of_boundedSymbol` (`PaperLib.Combinatorics.MatroidHodge`)
- `TauCeti` spectral decomposition and Perron–Frobenius theorems

## Module Overview & Source Correspondence

| Module | Source Coverage (`main.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `TokenGraph.lean` | Sections 1–2 (`F_k(G)`, $F_1 \simeq G$, $F_k \simeq F_{n-k}$, eq. (3)–(4)) | `TokenConfig`, `tokenGraph`, `tokenGraphOneIso`, `tokenGraphComplIso`, `tokenAdjMatrix`, `tokenDegMatrix`, `tokenSignlessLapMatrix`, `tokenLapMatrix`, `simpleGraphWeight` bridges |
| `TokenMatrix.lean` | Sections 1–2, 5 (eq. (1), (5), (6)–(8), complement conjugation) | `tokenHamiltonian`, `isMetzler_tokenHamiltonian`, `tokenTopEigenvalue`, `tokenHeatContent`, `posSemidef_tokenLapMatrix`, `tokenTopEigenvalue_neg_one`, `tokenTopEigenvalue_compl`, `tokenHeatContent_compl` |
| `PolyEncoding.lean` | Sections 2, 4 (subset/bounded polynomial encoding, slice generator) | `subsetPoly`, `levelPoly`, `tokenKappa`, `BoundedIdx`, `boundedVecToPoly`, `localEdgeGenPoly`, `globalGenPoly`, `exp_globalGenMatrix_mulVec_levelToBoundedVec` |
| `SpectralLimit.lean` | Sections 5–7 (Metzler positivity, shifted Perron witness, limits) | `isEntrywiseNonneg_exp_tokenHamiltonian`, `exists_nonneg_topEigenvector_tokenHamiltonian`, `tokenHeatContent_eq_sum_eigenvalues`, `tokenHeatContent_pos`, `tendsto_one_div_mul_log_tokenHeatContent`, `tendsto_exp_neg_smul_exp_mulVec_ones` |
| `LocalGate.lean` | Section 3 & eq. (9) (two-site gate, Hessian spectrum, sharpness) | `localGatePoly`, `twoSiteSymbolPoly`, `four_mul_toQuadraticForm'_twoSiteHessianMatrix`, `isLorentzian_twoSiteSymbolPoly`, `not_isLorentzian_twoSiteSymbolPoly_of_lt_neg_one`, `not_isLorentzian_twoSiteSymbolPoly_of_one_lt`, `isLorentzian_localGatePoly` |
| `GlobalFlow.lean` | Section 4 (initial polynomial, Lie–Trotter semigroup, cone closure) | `initTokenPoly`, `globalHeatFlowPoly`, `globalHeatFlowState`, `trotterApproxPoly`, `isLorentzian_globalHeatFlowState`, `globalHeatFlowState_eq_sum` |
| `FiniteTimeULC.lean` | Sections 1, 5 (Theorem 2: finite-time ULC, bivariate specialization) | `bivariateHeatPoly`, `bivariateHeatPoly_eq_bivarHomogenize`, `isLorentzian_bivariateHeatPoly`, `isUltraLogConcaveFin_tokenHeatContent`, `tokenHeatContent_ulc`, `normTokenHeatContent_mono_half` |
| `TopProjection.lean` | Section 7 (Corollary 7.1: $y$-derivative extraction, Perron polynomial) | `fixedLevelHeatPoly`, `fixedLevelHeatPoly_eq_extraction`, `isLorentzian_fixedLevelHeatPoly`, `topProjPoly`, `isLorentzian_topProjPoly`, `perronVecPoly_of_finrank_eq_one`, endpoint specializations |
| `SpectralConcavity.lean` | Sections 1, 6 (Theorem 1, Corollary 6.1: APS Conjectures 5 & 6) | `tokenTopEigenvalue_discrete_concave`, `tokenTopEigenvalue_mono_half_real`, `spectral_concavity_and_monotonicity`, `aps_conjecture5_signlessLap_weighted`, `aps_conjecture6_adj_weighted`, `aps_conjecture5_signlessLapSpectralRadius_simpleGraph`, `aps_conjecture6_adjSpectralRadius_simpleGraph` |
