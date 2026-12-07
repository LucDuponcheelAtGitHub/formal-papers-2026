# Spectral Properties of the Resistance Laplacian (`arXiv:2609.04768v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectral Properties of the Resistance Laplacian with Applications to Data Clustering and Anomaly Detection* by Priyavrat Deshpande and Gargi Lather (`arXiv:2609.04768v1`).

## Formalization Notes

**Paper**: Priyavrat Deshpande and Gargi Lather, *Spectral Properties of the Resistance Laplacian with Applications to Data Clustering and Anomaly Detection*, `arXiv:2609.04768v1` (`https://arxiv.org/abs/2609.04768`).

None.

## Source & Attribution

- **Title**: *Spectral properties of the resistance Laplacian with applications to data clustering and anomaly detection*
- **Author(s)**: Priyavrat Deshpande, Gargi Lather
- **Copyright**: Copyright © 2026 Priyavrat Deshpande, Gargi Lather (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04768 (`arXiv:2609.04768v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Every mathematical definition, construction, lemma, proposition, theorem, and corollary in Section 2 (*Structural and Spectral Theory of the Resistance Laplacian*) and Sections 3.1–3.2 (*A resistance-based graph partitioning objective* and *Normalized Resistance Cut and the Generalized Eigenproblem*) of `arXiv:2609.04768v1` is formalized inside `namespace Papers.arxiv_2609_04768` over finite graphs `SimpleGraph V` on canonical shared carriers (`SimpleGraph.lapMatrix`, `Matrix.pinv`, `Matrix.centeringProj`, `SimpleGraph.effectiveResistance`, `SimpleGraph.ascLapEigenvalue`, `Matrix.IsSymm.maxEigenvalue`, `Matrix.IsHermitian.posInertia`, `Matrix.IsHermitian.negInertia`, and `Matrix.nullity`).
- **Empirical sections without theorems**: Sections 3.3 (*Data clustering*) and 3.4 (*An exploratory anomaly detection experiment*) consist of exploratory empirical visualizations on UCI benchmark datasets (Iris, Wine, Digits) and synthetic two-blobs / two-moons point clouds and state no mathematical definitions, lemmas, propositions, theorems, or corollaries.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

| Module | Contents & Source Correspondence (`29aug.tex`, `arXiv:2609.04768v1`) |
|:--- |:--- |
| `Papers/arxiv_2609_04768/Defs.lean` | Mean-zero subspace `oneOrthogonal`; connected Moore–Penrose Laplacian identities `L L⁺ = L⁺ L = P` and uniqueness; effective resistance entrywise formula `r_{ij} = L⁺_{ii} + L⁺_{jj} - 2 L⁺_{ij}`; resistance matrix `resistanceMatrix` (`R`), transmissions `resistanceTransmission` (`t_i`), diagonal `resistanceTransmissionMatrix` (`𝓣`), and resistance Laplacian `resistanceLaplacian` (`𝓡 = diag(R 1) - R`, Eq. (1)); resistance centrality `resistanceCentrality` (`d_i`), average `avgResistanceCentrality` (`d̄`), deviations `resistanceDeviation` (`δ_i`), trace-free diagonal `resistanceDeviationMatrix` (`Δ`), accessibility predicates, `IsResistanceTransmissionRegular`, and `resistanceDeviationOp` (`T = Δ P + P Δ - Δ`, Definition 2.3). |
| `Papers/arxiv_2609_04768/CanonicalDecomposition.lean` | Lemma 2.1 (`resistanceMatrix_eq_decomp`: `R = D J + J D - 2 L⁺`); transmission identities `t_i = n d_i + tr(L⁺)`, `t̄ = 2 tr(L⁺)`, `t_i - t̄ = n δ_i`; Proposition 2.2 (`resistanceLaplacian_eq_expanded`); compression identity `T = P Δ P` and regularity equivalences `T = 0 ↔ Δ = 0 ↔` transmission regularity; Theorem 2.4 (`resistanceLaplacian_canonical_decomposition`: `𝓡 = 2 L⁺ + 2 n d̄ P + n T`, `canonical decomposition`); Proposition 2.10 (`dotProduct_resistanceDeviationOp_mulVec`); Corollary 2.11 (`resistanceLaplacianRestrict_eq`, `thm:restriction`). |
| `Papers/arxiv_2609_04768/DeviationSpectrum.lean` | Theorem 2.5 (`thm:spectrumT`): distinct deviations `distinctDeviation` (`α_1 < ⋯ < α_k`), level-set subspaces `deviationLevelSubspace` (`E_i`, `dim E_i = m_i - 1`), secular function `deviationSecularFun` (`f(λ)`), strict monotonicity and unique simple root `secularRoot` in each `(α_i, α_{i+1})`, and complete eigenvalue multiset decomposition `eigenvalues_resistanceDeviationOp_multiset`. |
| `Papers/arxiv_2609_04768/DeviationSubspaces.lean` | Corollary 2.6 (`funda subspaces T`): explicit characterizations of `ker T`, `Im T`, and `rank T` in all three cases (i) `m_0 > 0`, (ii) `m_0 = 0 ∧ s ≠ 0`, and (iii) `m_0 = 0 ∧ s = 0`. |
| `Papers/arxiv_2609_04768/DeviationInertia.lean` | Lemma 2.7 (`sign_centralSecularEigenvalue`, `sign lemma`); Theorem 2.8 (`matrixInertia_resistanceDeviationOp_*`, `inertia of T` across all four cases); Corollary 2.9 (`isIndefinite_resistanceDeviationOp_iff` and `isSemidefinite_resistanceDeviationOp_iff`, `indefiniteness`); connected graph witnesses (`K_3`, `P_3`, `P_4`, `pawGraph`, `triangleBridgeStarGraph`) realizing all inertia regimes. |
| `Papers/arxiv_2609_04768/LaplacianCoordinates.lean` | Orthonormal Laplacian eigenbasis `lapEigenbasisVec` (`u_2, …, u_n`), `lapEigenbasisMatrix` (`U`), `lapInvEigenvalueDiag` (`D_L`), `lapDeviationCoupling` (`M_L`); Theorem 2.12 (`transpose_lapEigenbasis_mul_resistanceLaplacian_mul`, `thm:lapbasis`); Proposition 2.13 (`lapCommutator_apply`, `commute_lapInvEigenvalueDiag_lapDeviationCoupling_iff`, `prop:commutator`); Theorem 2.14 (`isGreatest_resistanceLaplacian_oneOrthogonal`, `isGreatest_decomposed_resistanceLaplacian_oneOrthogonal`, `thm:variational`); Theorem 2.15 (`unit_eigenvector_maxEigenvalue_iff_maximizer_lapCoordObjective`, `maximizer_lapCoordObjective_iff_eigenvector`, `thm:eigenbasisoptimization`); Theorem 2.16 (`dotProduct_lapDeviationCoupling_mulVec`, `sSup_lapCoordObjective_eq_sSup_vertexEnergy`, `thm:vertexenergy`). |
| `Papers/arxiv_2609_04768/PartitionRelaxations.lean` | Definition 3.1 (`resistanceCut`), Definition 3.3 (`resistanceRatioCut`), and Theorem 3.4 (`resistanceRatioCut_continuous_relaxation`, `resistanceRatioCut_le_maxEigenvalue`, `thm:rrc`); Definition 3.6 (`transmissionVolume`, `normalizedResistanceCut`) and Theorem 3.7 (`isGreatest_nrc_continuous_relaxation`, `maxEigenvalue_symNormalized_is_max_generalizedEigenvalue`, `maximizer_nrc_relaxation_iff_generalized_eigenvector`, `thm:nrc`); balanced and nontrivial bipartition witnesses on `P_4`. |
