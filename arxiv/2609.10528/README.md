# Formalization of *The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Fu-Hsuan Ho,
*The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Ding--Song--Sun inequality via a maximum principle*
- **Author(s)**: Fu-Hsuan Ho
- **Copyright**: Copyright © 2026 Fu-Hsuan Ho (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10528 (`arXiv:2609.10528v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark example, intermediate lemma, theorem, corollary, and proof argument
in `dss_maximum_principle_polished.tex` is formalized inside
`namespace Papers.arxiv_2609_10528` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms or external megatheorems.

## Module Structure & Source Correspondence

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2609_10528/Defs.lean` | Section 1.1 (Gibbs measure definition, Definition 1.1 potential class, Remark 1.2), Section 2, Section 3.2 (rank-one interpolation, magnetization deficit) | `emnSupport`, `emnPosSupport`, `emnPotentialPartition`, `emnPotentialDensity`, `emnPotentialMeasure`, `IsEMNPotential`, `IsEMNSingleSiteMeasure`, `quadraticTiltMeasure`, `symmetricRestrictMeasure`, `phiFourPotential`, `sinhGordonPotential`, `IsFerromagneticCoupling`, `gibbsExponent`, `gibbsWeight`, `gibbsPartition`, `gibbsMeasure`, `magnetization`, `spinCov`, `oneSitePartition`, `oneSiteTiltedMeasure`, `oneSiteMagnetization`, `interpExponent`, `interpWeight`, `interpPartition`, `interpMeasure`, `interpMagnetization`, `interpCov`, `magnetizationDeficit`, `posCoordFinset`, `magnetization_neg`, `magnetization_zero`, `dss_ineq_iff_midpoint_nonneg`, `gibbsExponent_eq_sum_lt` |
| `Papers/arxiv_2609_10528/OneSite.lean` | Section 2 Gaussian tail bound ($\int e^{\kappa x^2}\nu(\mathrm{d}x) < \infty$), Lemma 2.1, and Remark 1.2 ($\varphi^4$ and sinh-Gordon models) | `IsEMNPotential.exists_gaussian_moment`, `IsEMNSingleSiteMeasure.exists_gaussian_moment`, `IsEMNSingleSiteMeasure.oneSiteMagnetization_eq`, `IsEMNSingleSiteMeasure.oneSiteMagnetization_neg`, `IsEMNSingleSiteMeasure.antitoneOn_deriv_oneSiteMagnetization`, `IsEMNSingleSiteMeasure.deriv_deriv_oneSiteMagnetization_nonpos`, `IsEMNSingleSiteMeasure.oneSiteMagnetization_sub_even`, `IsEMNSingleSiteMeasure.antitoneOn_oneSiteMagnetization_sub`, `IsEMNSingleSiteMeasure.oneSiteMagnetization_add_sub_le_two_mul`, `IsEMNSingleSiteMeasure.quadraticTiltMeasure`, `IsEMNSingleSiteMeasure.symmetricRestrictMeasure`, `isEMNPotential_phiFourPotential`, `isEMNPotential_sinhGordonPotential`, `integrable_gibbsWeight_of_phiFourPotential`, `integrable_gibbsWeight_of_sinhGordonPotential` |
| `Papers/arxiv_2609_10528/TruncationFKG.lean` | Section 1.1 (field-derivative identity), Section 2 (FKG inequality), and Section 3.1 (truncation to bounded spins) | `hasDerivAt_log_gibbsPartition_single`, `hasDerivAt_magnetization_single`, `deriv_magnetization_single`, `spinCov_zero_eq_integral`, `tendsto_gibbsPartition_symmetricRestrictMeasure`, `tendsto_magnetization_symmetricRestrictMeasure`, `tendsto_spinCov_symmetricRestrictMeasure`, `spinCov_nonneg_of_forall_integrable`, `spinCov_nonneg`, `spinCov_nonneg_of_bounded_emn` |
| `Papers/arxiv_2609_10528/InterpolationPDE.lean` | Section 3.2 (rank-one interpolation, magnetization flow, bounded-coefficient bounds) | `interpCoupling`, `isFerromagneticCoupling_interpCoupling`, `interpMeasure_eq_gibbsMeasure`, `interpMagnetization_eq_magnetization`, `interpCov_eq_spinCov`, `IsBoundedSupportMeasure`, `deficitDriftQ`, `deficitDriftR`, `deficitCoupling`, `abs_magnetizationDeficit_le`, `abs_deficitDriftQ_le`, `abs_deficitDriftR_le`, `deficitCoupling_le`, `deriv_interpPartition_t`, `deriv_interpMagnetization_t` |
| `Papers/arxiv_2609_10528/Interpolation.lean` | Section 3.2 (deficit flow PDE, FKG cooperativity, strict barrier, Lemma 3.1 positivity preservation) | `deriv_magnetizationDeficit_t`, `barrierRho`, `barrierRate`, `deficitBarrier`, `deficitBarrier_strict_ineq`, `interpCov_nonneg`, `deficitCoupling_nonneg_of_isFerromagneticCoupling`, `deficitBarrier_pos_of_boundary`, `magnetizationDeficit_nonneg_of_parabolic_boundary` |
| `Papers/arxiv_2609_10528/BoundedSpinDSS.lean` | Section 3.3 (double induction on $(n, p) = (|V|, |V_+|)$, interpolated positivity, and edge-restoration limit $\varepsilon \downarrow 0$) | `dss_midpoint_eq_zero_of_card_posCoordFinset_eq_zero`, `magnetization_eq_oneSiteMagnetization_of_subsingleton`, `dss_midpoint_nonneg_of_card_le_one`, `deletedCoordIncrement`, `edgeRestoreWeight`, `deletedVertexCoupling`, `magnetizationDeficit_init_nonneg`, `magnetizationDeficit_bdry_nonneg`, `dss_midpoint_nonneg_of_boundedSupport` |
| `Papers/arxiv_2609_10528/MainResults.lean` | Section 1.1 (Theorem 1.3 Ding--Song--Sun and midpoint inequalities; Corollary 1.4 zero-field covariance majorant; Remark 1.2 models) | `dss_midpoint_nonneg`, `ding_song_sun_inequality`, `ding_song_sun_sub_le_two_mul`, `spinCov_le_spinCov_zero`, `spinCov_nonneg_and_le_zero`, `spinCov_le_zero_field_twoPoint`, `ding_song_sun_phiFourPotential`, `spinCov_majorant_phiFourPotential`, `ding_song_sun_sinhGordonPotential`, `spinCov_majorant_sinhGordonPotential` |
| `Papers/arxiv_2609_10528.lean` | Root umbrella re-exporting all modules of `Papers/arxiv_2609_10528/` | Public imports of `Defs`, `OneSite`, `TruncationFKG`, `InterpolationPDE`, `Interpolation`, `BoundedSpinDSS`, and `MainResults` |

## Formalization Notes

No mathematical discrepancies or errata were identified in the compiled source
`dss_maximum_principle_polished.tex` of Fu-Hsuan Ho,
*The Ding--Song--Sun inequality via a maximum principle* (`arXiv:2609.10528`). All
definitions, lemmas, theorems, corollaries, and displayed equations are formalized as stated
in the paper under standard Lean axioms.
