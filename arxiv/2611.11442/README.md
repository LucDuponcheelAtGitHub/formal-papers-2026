# A Geometry-Robust Nečas-Type Inequality for Stokes Preconditioning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qi Xin, Yan Xie, and Shihua Gong, *A Geometry-Robust Nečas-Type Inequality for Stokes Preconditioning* (`arXiv:2611.11442v2`).

All formal definitions, intermediate lemmas, main theorems, and non-vacuity witnesses across Sections 1–4 of [`arXiv:2611.11442v2`](https://arxiv.org/abs/2611.11442) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

## Source & Attribution

- **Title**: *A Geometry-Robust Ne\v{c}as-Type Inequality for Stokes Preconditioning*
- **Author(s)**: Qi Xin, Yan Xie, Shihua Gong
- **Copyright**: Copyright © 2026 Qi Xin, Yan Xie, Shihua Gong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11442 (`arXiv:2611.11442v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2611_11442.lean`: umbrella module re-exporting all submodules below.
- `Papers/arxiv_2611_11442/Defs.lean`: core Section 2 setting (`boundaryDist`, `gradNegNorm`, `IsWeightedEnergy`, `kDeltaNormSq`, `kDeltaNorm`, `AdmitsBoundaryHardy`), the div–curl bound `norm_sobolevDivH10L_le_sobolevGradL`, constant-shift invariance (`kDeltaNorm_add_const`), and definiteness on `L²₀(Ω)` (`eq_zero_of_mem_l2ZeroMeanSubmodule_of_kDeltaNorm_eq_zero`).
- `Papers/arxiv_2611_11442/WhitneyCovering.lean`: dyadic Whitney cube decomposition and smooth partition of unity (`lem_whitney_covering`, Section 3.1).
- `Papers/arxiv_2611_11442/CubeNecas.lean`: local Nečas inequality on open cubes (`lem_cube_necas`, Section 3.2).
- `Papers/arxiv_2611_11442/DualLocalization.lean`: negative-norm localization lemma (`lem_dual_localization`, Section 3.2).
- `Papers/arxiv_2611_11442/WeightedNecas.lean`: main geometry-robust distance-weighted Nečas inequality (`thm_weighted_necas`, `kDeltaNorm_le_weightedNecasConst`, Section 3.3).
- `Papers/arxiv_2611_11442/BoundaryHardy.lean`: boundary Hardy inequality on bounded Lipschitz domains (`lem_boundary_hardy`, Section 3.4).
- `Papers/arxiv_2611_11442/NormEquivalence.lean`: reverse Hardy estimate (`lem_hardy_reverse`), two-sided distance-weighted norm equivalence (`cor_delta_equivalence`, `cor_delta_equivalence_of_isBoundedLipschitzDomain`), and Remark `rem:uniform_hardy` specializations (`cor_delta_equivalence_hardy_le_two`, `cor_delta_equivalence_hardy_le_four`, `ball_norm_equivalence_nonvacuous`, Section 3.4).
- `Papers/arxiv_2611_11442/StokesMatrix.lean`: discrete Stokes block system, Schur complement (`discreteSchurMatrix`), discrete Riesz/preconditioner identity (`discreteRieszMatrix`, `discreteRieszMatrix_eq_mul_inv_mul`), discrete variational identities, zero-mean K-functional equivalence, and preconditioned generalized eigenvalue bounds (`spectrum_preconditioned_mem_Icc`, `conditionNumber_preconditioned_le`, Section 4).
- `Papers/arxiv_2611_11442/StokesPreconditioning.lean`: continuous Schur complement form (`continuousSchurForm`, `continuousSchurForm_equiv`), inf-sup equivalence (`necas_iff_infsup_schur`), upper triangular block preconditioner (`stokesUpperPreconditioner`, `stokesUpperPreconditioner_solve_iff`), end-to-end discrete spectral comparison (`DiscretePreconditionerBounds`, `stokes_preconditioning_spectral_bounds`, `galerkin_stokes_preconditioning_bounds`, `stokes_preconditioning_spectral_bounds_of_isBoundedLipschitzDomain`), and concrete `2 × 2` SPD witness (`discrete_stokes_preconditioning_witness`, Section 4).

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) |
| --- | --- |
| §2 | `boundaryDist`, `gradNegNorm`, `IsWeightedEnergy`, `kDeltaNorm`, `AdmitsBoundaryHardy`, `kDeltaNorm_add_const`, `eq_const_ae_of_kDeltaNorm_eq_zero` (`Defs.lean`) |
| §3 Theorem `thm:weighted_necas` (`\label{eq:weighted_necas}`, L304–315) | `thm_weighted_necas`, `kDeltaNorm_le_weightedNecasConst`, `weightedNecasConst` (`WeightedNecas.lean`) |
| §3.1 Lemma `lem:whitney_covering` (`\label{eq:whitney_covering_bounds}`, L326–360) | `lem_whitney_covering`, `whitneyPartition`, `WhitneyIndex`, `whitneyCube`, `whitneyOpenCube` (`WhitneyCovering.lean`) |
| §3.2 Lemma `lem:cube_necas` (`\label{eq:cube_necas}`, L369–376) | `lem_cube_necas`, `cubeNecasConst` (`CubeNecas.lean`) |
| §3.2 Lemma `lem:dual_localization` (`\label{eq:dual_localization}`, L381–415) | `lem_dual_localization`, `sobolevH10VecExtendByZeroL`, `lpRestrict` (`DualLocalization.lean`) |
| §3.4 Lemma `lem:boundary_hardy` (`\label{eq:hardy}`, L483–495) | `lem_boundary_hardy` (`BoundaryHardy.lean`) |
| §3.4 Lemma `lem:hardy_reverse` (`\label{eq:hardy_reverse}`, L502–569) | `lem_hardy_reverse`, `gradNegNorm_le_of_admitsBoundaryHardy` (`NormEquivalence.lean`) |
| §3.4 Corollary `cor:delta_equivalence` (`\label{eq:delta_equivalence}`, L571–590) | `cor_delta_equivalence`, `cor_delta_equivalence_of_isBoundedLipschitzDomain`, `ball_norm_equivalence_nonvacuous` (`NormEquivalence.lean`) |
| §3.4 Remark `rem:uniform_hardy` (L592–607) | `cor_delta_equivalence_hardy_le_two`, `cor_delta_equivalence_hardy_le_four` (`NormEquivalence.lean`) |
| §4.1 (`\label{eq:stokes_block_system}`, L609–680) | `stokesBlockMatrix`, `discreteSchurMatrix`, `dotProduct_discreteSchurMatrix_eq_sSup`, `galerkin_discreteSchur_eq_sSup`, `continuousSchurForm`, `continuousSchurForm_eq_sSup`, `continuousSchurForm_equiv`, `necas_iff_infsup_schur` (`StokesMatrix.lean`, `StokesPreconditioning.lean`) |
| §4.2 (`\label{eq:discrete_K_norm}`, L682–770) | `discreteRieszMatrix`, `discreteRieszMatrix_eq_mul_inv_mul`, `galerkin_discreteRiesz_eq_sInf`, `stokesUpperPreconditioner`, `stokesUpperPreconditioner_solve_iff`, `DiscretePreconditionerBounds`, `stokes_preconditioning_spectral_bounds`, `galerkin_stokes_preconditioning_bounds`, `stokes_preconditioning_spectral_bounds_of_isBoundedLipschitzDomain`, `discrete_stokes_preconditioning_witness` (`StokesMatrix.lean`, `StokesPreconditioning.lean`) |

## Scope Notes

- All mathematical definitions, theorems, lemmas, corollaries, and algebraic/variational identities in Sections 1–4 are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- For Remark `rem:uniform_hardy` (citing Laptev–Sobolev 2008 for convex domains with `CH ≤ 2` and Ancona 1986 for planar simply connected domains with `CH ≤ 4`), the paper notes those domain-class bounds without proving them; `cor_delta_equivalence_hardy_le_two` and `cor_delta_equivalence_hardy_le_four` formalize the resulting `√5` and `√17` norm-equivalence bounds explicitly under `AdmitsBoundaryHardy Ω CH` with `CH ≤ 2` and `CH ≤ 4`, respectively.
- Section 5 (`sec:numerical`, lines 771–1247) and Section 6 (`sec:conclusion`, lines 1248–1288) report empirical finite-element / PETSc / FGMRES / AMG / Gmsh benchmark experiments and qualitative conclusions, containing no formal mathematical theorems or proofs.
