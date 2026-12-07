# Lean 4 Formalization of `arXiv:2607.28808`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds for
Cut-Cell Finite-Volume Methods"* (`arXiv:2607.28808v3`). All compiled definitions, constructions,
lemmas, theorems, corollaries, and structural remarks in Sections 2–9—together with the analytical
operator, norm, step-count, conservation, and threshold identities of Section 10—are formally
verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external axiomatized megatheorems.

## Formalization Notes

Source inspected: Justo E. Karell, *"Spectral Analysis and Redistribution Thresholds for Cut-Cell
Finite-Volume Methods"*, `arXiv:2607.28808v3`
(`defect_subspaces_master_ANM_terminology_verified.tex`,
submitted 2026-08-10, updated 2026-08-11).

None.

## Source & Attribution

- **Title**: *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume Methods*
- **Author(s)**: Justo E. Karell
- **Copyright**: Copyright © 2026 Justo E. Karell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28808 (`arXiv:2607.28808v3`, submitted 2026-08-10, updated 2026-08-11); arXiv math.NA / cs.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers.arxiv_2607_28808`)

| Module | Coverage |
| --- | --- |
| [`Papers/arxiv_2607_28808.lean`](Papers/arxiv_2607_28808/) | Root export umbrella re-exporting all 10 paper modules |
| [`UpwindCharPoly.lean`](Papers/arxiv_2607_28808/UpwindCharPoly.lean) | Sec. 2.1–2.2: 1D upwind matrix `A`, rank-one form, `P_alpha(q)`, Banach contraction fixed point `q_u(alpha)`, and Rouché simplicity (Eqs. (2)–(8)) |
| [`UpwindModel.lean`](Papers/arxiv_2607_28808/UpwindModel.lean) | Sec. 2.2–2.3: Unique unbounded eigenvalue (Theorem 2.1), limiting redistribution threshold `L = 2` (Corollary 2.2), finite-`alpha` threshold (Eq. (12)), eigenvector localization (Theorem 2.3), and `N = 4` witnesses |
| [`CellMergingDefs.lean`](Papers/arxiv_2607_28808/CellMergingDefs.lean) | Sec. 3.1–3.2: Neighborhood merge `M`, merged update `A_ℛ`, and scalar-blended operator `A_s` (Eqs. (14), (15), (21)) |
| [`CellMergingAlignment.lean`](Papers/arxiv_2607_28808/CellMergingAlignment.lean) | Sec. 3.1 & 10.2: Physical-width conservation, rank-one jump identity for `D(U)`, volume-weighted `l²` norm/inner product, induced operator norm (Eq. (52)), and `O(alpha)` alignment (Theorem 3.1) |
| [`RedistributionCharPoly.lean`](Papers/arxiv_2607_28808/RedistributionCharPoly.lean) | Sec. 3.2: Blended characteristic polynomial `G_N(q; alpha, L, s)`, conservation eigenvalue `1`, exact determinant factorization, and root-multiset identity (Eqs. (24)–(25)) |
| [`RedistributionCrossing.lean`](Papers/arxiv_2607_28808/RedistributionCrossing.lean) | Sec. 3.2: Exact `-1`-crossing threshold `s_{-1}^{(N)}(alpha, L)`, `O(alpha ^ 3)` expansion (Eqs. (26)–(27)), monotonicity of `s_0(L)`, and localized negative-real branch (Theorem 3.2) |
| [`RedistributionThreshold.lean`](Papers/arxiv_2607_28808/RedistributionThreshold.lean) | Sec. 3.2: Local redistribution threshold (Theorem 3.2), practical leading-order corollary (Corollary 3.3), subcritical `L < 2` stability (`unstabilized_stable_below_two`), and `N = 4` rational witness |
| [`MultiCutAndFiniteVolume.lean`](Papers/arxiv_2607_28808/MultiCutAndFiniteVolume.lean) | Secs. 4–8: Spectral clustering (Theorem 4.2), invariant-subspace projector (Theorem 4.3), multi-cut (Corollary 5.1), `d`-dimensional (Corollary 6.1), assembled finite-volume block criteria (Theorem 7.1), bounded-flux formula (Theorem 8.1), and 6-cell / 2D `3×3` witnesses |
| [`MusclScheme.lean`](Papers/arxiv_2607_28808/MusclScheme.lean) | Sec. 9: MUSCL--minmod limiter sign-magnitude & homogeneity identities, one-cut periodic MUSCL operator, localized crossing threshold `s_M` (Theorem 9.1), and SSPRK2 crossing (Corollary 9.3) |
| [`MusclBenchmark.lean`](Papers/arxiv_2607_28808/MusclBenchmark.lean) | Sec. 10.3–10.4: Pairwise blended operator, outflow CFL, assembled threshold `s_2D`, `n_step`/`λ_act` rounding, evenly spaced layout separation, multi-cut & BG24/αβ0 comparators, exact mass conservation, error functionals, and rational benchmark thresholds |

### Reusable Domain Modules (`PaperLib.Analysis.Spectral.SingularBlock.*`)

* `PaperLib/Analysis/Spectral/SingularBlock/Basic.lean`: Block permutations `cutCellSubspace`, block `l²` operator norm estimates, and `Matrix.SingularBlockFamily` / `IsAsymptoticCutCell` (Assumption 4.1).
* `PaperLib/Analysis/Spectral/SingularBlock/Spectrum.lean`: Scaled matrix resolvent perturbation, eigenvalue clustering, and `O(1)` refinement for diagonalizable leading blocks (Theorem 4.2).
* `PaperLib/Analysis/Spectral/SingularBlock/BlockResolvent.lean`: Holomorphic Schur-complement resolvent blocks and circle Riesz projections.
* `PaperLib/Analysis/Spectral/SingularBlock/Subspace.lean`: Dimension invariance (`finrank = m`) and direct-sum decomposition into generalized eigenspaces (Theorem 4.3, Remark 4.4 on non-simple `Gamma`).
* `PaperLib/Analysis/Spectral/SingularBlock/ProjectionGap.lean`: `O(α ^ p)` and `O(α ^ (p / 2))` orthogonal projector and subspace-gap convergence bounds (Theorem 4.3).
* `PaperLib/Analysis/Spectral/SingularBlock/Witnesses.lean`: Permutation-invariant `Matrix.unboundedRieszSubspace` and concrete diagonalizable (`1×1` + `2×2`) and defective Jordan (`2×2` + `2×2`) witnesses.

## Source Correspondence

| Paper Item / Section | Equations | Lean Declaration(s) (`Papers.arxiv_2607_28808.*`) |
| --- | --- | --- |
| Sec. 2.1–2.2 | Eqs. (2)–(8) | `backgroundUpwindMatrix`, `cutCellUpwindMatrix`, `cutCellUpwindMatrix_eq_background_add_rankOne`, `upwindCharPoly`, `det_sub_cutCellUpwindMatrix_eval`, `charpoly_roots_cutCellUpwindMatrix`, `localizedRoot`, `rootMultiplicity_upwindCharPoly_localizedRoot`, `localizedRoot_isBigO` |
| Theorem 2.1 | Eq. (9) | `localizedEigenvalue`, `localizedEigenvalue_mem_spectrum_and_rootMultiplicity`, `localizedEigenvalue_isBigO`, `exists_bound_other_eigenvalues` |
| Corollary 2.2 | Eqs. (10)–(11) | `localizedEigenvalue_fixedL_uniform_bound`, `one_mem_spectrum_cutCellUpwindMatrix`, `regular_branches_fixedL_asymptotics`, `limiting_redistribution_boundary` |
| Sec. 2.2 (finite-`α` crossing) | Eq. (12) | `finiteAlphaCutCellThreshold`, `localizedEigenvalue_at_finiteAlphaCutCellThreshold`, `finiteAlphaCutCellThreshold_sub_two_isBigO` |
| Theorem 2.3 | Eq. (13) | `forwardUpwindSteps`, `localizedEigenvector`, `cutCellUpwindMatrix_mulVec_localizedEigenvector`, `localizedEigenvector_component_isBigO`, `localizedEigenvector_sub_single_norm_isBigO` |
| Sec. 3.1 | Eqs. (14)–(19) | `mergedNeighborhoodValue`, `mergeMatrix`, `cellMergingMatrix`, `local_mass_conservation`, `cellMergingCorrection_eq_smul_direction`, `cellMergingDelta_eq_jumps`, `volumeWeightedInner`, `volumeWeightedNorm`, `volumeWeightedAlignment` |
| Theorem 3.1 | Eq. (20) | `cellMergingCorrection_alignment_uniform_bound`, `cellMergingCorrection_alignment_isBigO`, `cellMergingCorrection_alignment_fixedLam_isBigO` |
| Sec. 3.2 | Eqs. (21), (24)–(27) | `blendedCellMergingMatrix`, `upwindMergedCharPoly`, `charpoly_roots_blendedCellMergingMatrix`, `crossingRoot`, `exactRedistributionThreshold`, `neg_one_mem_spectrum_blendedCellMergingMatrix_iff`, `exactRedistributionThreshold_sub_isBigO` |
| Theorem 3.2 & `s_0(L)` | Eqs. (26)–(28) | `leadingThreshold`, `leadingThreshold_strictMonoOn`, `leadingThreshold_tendsto_atTop`, `localized_eigenvalue_branch`, `local_redistribution_threshold` |
| Corollary 3.3 | Eq. (29) | `leadingThreshold_practical_corollary`, `unstabilized_stable_below_two`, `concrete_four_cell_redistribution_threshold` |
| Sec. 4 (Assumption 4.1, Theorems 4.2–4.3, Remark 4.4) | Eqs. (30)–(33) | `singular_block_unbounded_spectrum`, `singular_block_invariant_subspace_proj`, plus `Matrix.SingularBlockFamily.*` |
| Corollary 5.1 | Eqs. (34)–(36) | `AreNonAdjacentCutCells`, `multiCutLocalCFL`, `multiCutUpwindMatrix`, `multi_cut_separated_spectrum_and_subspace`, `concrete_two_cut_six_cell` |
| Corollary 6.1 | Eqs. (37)–(39) | `dDimGrid`, `dDimUpwindNeighbor`, `dDimSummedCFL`, `dDimCutCellUpwindMatrix`, `ddim_cut_cell_localized_mode`, `concrete_two_dim_cut_cell` |
| Theorem 7.1 | Eqs. (40)–(41) | `assembledSingularBlockFamily`, `assembledSingularBlockFamily_matrix`, `assembledOperator_isAsymptoticCutCell` |
| Theorem 8.1 | Eqs. (43)–(44) | `boundedFluxMatrix`, `cutCellFluxDiffCoeff`, `bounded_flux_isAsymptoticCutCell_and_spectrum`, `boundedFluxMatrix_upwind_eq_cutCellUpwindMatrix` |
| Theorem 9.1 & Remark 9.4 | Eqs. (45)–(47) | `minmod_eq_sign_min_abs`, `minmod_smul`, `musclLocalThreshold`, `localMusclBranchMap_eq_neg_iff`, `localMusclEuler_eq_localMusclBranchMap_on_branch`, `localMusclEuler_crossing_consistent`, `musclLocalThreshold_asymptotics`, `hasDerivAt_musclLocalEigenvalue`, `eventually_pos_musclLocalEigenvalueDeriv_at_threshold` |
| Corollary 9.3 & Remark 9.2 | Eq. (51) | `periodicMusclEuler`, `blendedPeriodicMusclEuler`, `ssprk2Amplification`, `localMusclSSPRK2_crossing_threshold`, `localMusclSSPRK2_branch_crossing` |
| Sec. 10.2–10.4 | Eq. (52) & Sec. 10.3–10.4 benchmark definitions | `volumeWeightedMatrixNorm_eq_sSup`, `blendedPairOperator`, `cutCellOutflowCFL`, `assembledSpectralThreshold`, `benchmarkStepCount`, `benchmarkActualCFL_le_nominal`, `evenCutCellIndex_separated`, `multiCellMerge`, `bg24Operator`, `alphaBetaZeroOperator`, `sum_mul_*`, `discreteL1Error`, `discreteLInfError`, `discreteMassDrift_eq_zero_of_conserves`, `relativeErrorReduction`, rational threshold evaluations |

*(Note: Section 10 empirical tables and figure plots report finite-resolution numerical simulations rather than mathematical theorems; all mathematical definitions, conservation laws, step-rounding bounds, and rational parameter identities underlying those benchmarks are formalized above.)*

## Verification

All mathematical statements in the compiled paper hold as written; see
`## Formalization Notes`.

```bash
lake build \
  PaperLib.Analysis.Spectral.SingularBlock.{Basic,Spectrum,BlockResolvent,Subspace,ProjectionGap,Witnesses}
lake exe axioms --module Papers.arxiv_2607_28808
```
