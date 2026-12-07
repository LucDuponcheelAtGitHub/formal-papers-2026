# Formalization of *Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes on statement boundary conditions encountered while formalizing `Manuscript_0521.tex` (`arXiv:2605.24479v1`, dated 2026-05-23) in Lean 4 under standard Lean axioms.

### 1. Secular-Equation Dichotomy at Zero Chord Weight (Lemma 4.1)

- **Source location**: `Manuscript_0521.tex`, Section 4 (line 493) and Section 4.1, Lemma 4.1 (lines 503–528).
- **Note**: Section 4 opens with the standing convention $w \ge 0$ (line 493), and Lemma 4.1 asserts that every eigenvalue $\mu$ of $L + w\boldsymbol{b}\boldsymbol{b}^\top$ either coincides with an eigenvalue of $L$ having an eigenvector orthogonal to $\boldsymbol{b} = \boldsymbol{e}_p - \boldsymbol{e}_q$, or satisfies the resolvent secular equation $1 + w\boldsymbol{b}^\top (L - \mu I)^{-1} \boldsymbol{b} = 0$ (equivalently $1 + w \sum_{k=1}^{n-1} \beta_k(p,q)^2 / (\lambda_k - \mu) = 0$). When $w = 0$, every eigenvalue $\mu = \lambda_k$ of $L$ whose $\lambda_k$-eigenspace contains no vector orthogonal to $\boldsymbol{b}$ (in particular, any simple eigenvalue with $\beta_k(p,q) \ne 0$) is an eigenvalue of $L + 0\cdot \boldsymbol{b}\boldsymbol{b}^\top = L$ for which $L - \mu I$ is singular and $1 + 0 \cdot r = 1 \ne 0$ for every $r \in \mathbb{R}$, so neither branch of the dichotomy holds.
- **Formalization resolution and counterexample witness**:
  - `RankOneSpectral.secular_dichotomy_of_pos` proves the full dichotomy under the positive-weight assumption $0 < w$.
  - `RankOneSpectral.exists_secular_dichotomy_false_at_zero` provides an explicit counterexample at $w = 0$: on the connected weighted 4-cycle with conductances $(2, 1, 2, 1)$ and admissible chord $s(0, 2)$, the algebraic connectivity $\mu = \lambda_1(L) = 2$ is simple ($\lambda_1 = 2 < 4 = \lambda_2$), satisfies $\boldsymbol{b}_{0,2}^\top v \ne 0$ for every nonzero eigenvector $v$ of $\mu$, makes $L - \mu I$ non-invertible, and fails $1 + 0\cdot r = 0$ for all $r \in \mathbb{R}$.

### 2. Sorted Scan Record Criterion Under Objective Ties (Section 5)

- **Source location**: `Manuscript_0521.tex`, Section 5 ("Front extraction and screening", lines 968–974).
- **Note**: Lines 969–972 state that for a finite evaluated set $\mathcal{Q}$, the Pareto set $\mathcal{E}_{\mathrm{P}}(\mathcal{Q})$ can be extracted by sorting candidates in decreasing $\bar\Delta_e$ (breaking ties by decreasing $\bar{\mathcal{I}}_e$) and retaining *strictly* those candidates that set a new record in $\bar{\mathcal{I}}_e$. When two distinct candidate chords tie identically in both $(\mathcal{I}_e, \Delta_e)$, retaining only candidates that strictly improve the running maximum $\bar{\mathcal{I}}_e$ drops subsequent tied Pareto-efficient chords: it recovers the normalized front image $\mathcal{F}_{\mathrm{P}}(\mathcal{Q})$ (and recovers $\mathcal{E}_{\mathrm{P}}(\mathcal{Q})$ when $(\mathcal{I}_e, \Delta_e)$ is injective on $\mathcal{Q}$), whereas recovering the full efficient chord set $\mathcal{E}_{\mathrm{P}}(\mathcal{Q})$ requires retaining ties equal to the active record when $\Delta_e$ also matches.
- **Formalization resolution and counterexample witness**:
  - `ParetoScreening.normParetoFront_eq_strictRecordScan` proves that strict new-record retention (`strictRecordScan`) recovers $\mathcal{F}_{\mathrm{P}}(\mathcal{Q})$, and `ParetoScreening.strictRecordScan_eq_paretoEfficientChords_of_injOn` proves recovery of $\mathcal{E}_{\mathrm{P}}(\mathcal{Q})$ when $(\mathcal{I}_e, \Delta_e)$ is injective on $\mathcal{Q}$.
  - `ParetoScreening.mem_tieRecordScan_iff` proves that tie-retaining record scanning (`tieRecordScan`) characterizes membership in $\mathcal{E}_{\mathrm{P}}(\mathcal{Q})$ for arbitrary finite lists.
  - `ParetoScreening.uniformCycle4_pareto_tie_witness` exhibits the discrepancy on the uniform 4-cycle ($c_i = 1$, $\hat w = 1$): the two admissible chords $e_0 = s(0,2)$ and $e_1 = s(1,3)$ satisfy $\mathcal{I}_{e_0} = \mathcal{I}_{e_1} = 1$ and $\Delta_{e_0} = \Delta_{e_1} = 0$, giving $|\mathcal{E}_{\mathrm{P}}(\mathcal{E}_{\mathrm{ch}})| = 2$ and `tieRecordScan = [e₀, e₁]`, whereas `strictRecordScan = [e₀]`.

### 3. Clarificatory Formalization Notes (Preserved Conventions)

- **Simple-Fiedler standing convention (Corollary 4.9)**: Section 4.2 introduces the standing hypothesis $\lambda_1(L) < \lambda_2(L)$ (line 579, noting that when $\lambda_1 = \lambda_2$, interlacing gives $\Delta_{p,q}(w) = 0$ for every chord). Corollary 4.9 (lines 792–818) uses the nondegeneracy condition $c_0(\lambda_2 - \lambda_1) \le \Delta^\star(w)$ with $c_0 \in (0, 1]$ and divides by $\Delta^\star(w)$; `DeterministicSelection.cor_main_optimal_disc_ratio` explicitly retains `algConn L < eigInc L 2` so $\Delta^\star(w) > 0$.
- **Boundary condition in Lemma A.1**: Lemma A.1 (Appendix A.1, lines 1590–1596) states $g(0) = g(1)$ on $[0, 1]$, which is unused in the Fubini/FTC integration-by-parts proof; `PeriodicQuadrature.abs_avg_sub_integral_le_of_ftc` and `PeriodicQuadrature.abs_avg_sub_inv_mul_integral_le_of_ftc` prove the slightly more general estimate without $g(0) = g(1)$.

## Source & Attribution

- **Title**: *Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence*
- **Author(s)**: Jiarong Deng, Liu Chang, Quanshun Yang
- **Copyright**: Copyright © 2026 Jiarong Deng, Liu Chang, Quanshun Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24479 (`arXiv:2605.24479`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical results of `Manuscript_0521.tex` (`arXiv:2605.24479v1`, dated 2026-05-23) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and all declarations isolated inside `namespace Papers.arxiv_2605_24479`.

All mathematical definitions, propositions, lemmas, theorems, corollaries, and algorithmic/metric definitions in Sections 2–5, Section 6.1, Appendices A.1–A.4, and Appendix B are proved constructively or deductively in Lean 4. Two minor boundary conditions documented in [Formalization Notes](#formalization-notes) are reflected faithfully in the formalized statements (`0 < w` in the secular dichotomy of Lemma 4.1, and tie-retaining scan `tieRecordScan` vs. strict-record scan `strictRecordScan` in Section 5), and Corollary 4.9 (`cor_main_optimal_disc_ratio`) retains Section 4.2's standing simple-Fiedler assumption `algConn L < eigInc L 2` (without which `Δ⋆(w) = 0` on degenerate cycles). The Monte Carlo simulation runs, plots, and empirical tables in Sections 6.2–6.4 are empirical experiments not re-executed.

## Module Architecture

| Module | Paper Sections & Results | Principal Declarations (`Papers.arxiv_2605_24479`) |
|:--- |:--- |:--- |
| `Defs.lean` | §2.1, §2.4, §3.1, §4.3 (Definition 2.3, Assumption 4.7) | `weightedCycleNetwork`, `chordNetwork`, `chordLaplacian`, `admissibleChords`, `eigInc`, `algConn`, `spectralGap`, `deltaGain`, `effRes`, `kirchhoffIndex`, `kirchhoffGain`, `networkCoherence`, `edgeRes`, `totalRes`, `directedArcRes`, `prefixRes`, `cycleResDist`, `discrepancyD`, `discParam`, `nearAntipodalChords`, `IsBoundedConductance`, `IsNativeChordScale` |
| `ConsensusCoherence.lean` | §2.2–2.4 (Proposition 2.1, Eqs. (2.2)–(2.3), (2.6), (2.9)) | `IsConsensusSDE`, `IsDisagreementSDE`, `ouCoord`, `disagCov`, `steadyStateCov`, `tendsto_disagCov`, `tendsto_avg_disag_var_eq_networkCoherence`, `tendsto_pairwise_diff_sq_eq_effRes`, `exists_consensusSDE_solution_of_connected`, `exists_consensusSDE_fin3_cycle_witness` |
| `ResistanceKirchhoff.lean` | §3 (Lemmas 3.1–3.2, Theorem 3.3, Corollary 3.4, Remark 3.5), §5 (Eq. (5.8)) | `weightedCycle_effRes_eq`, `chord_effRes_pair_eq`, `chord_kirchhoffGain_eq`, `kirchhoffGain_eq_fast`, `strictAntiOn_chord_effRes_endpoints`, `convexOn_chord_effRes_endpoints`, `strictMonoOn_kirchhoffGain`, `concaveOn_kirchhoffGain`, `cor_selection_endpointResReduction`, `cor_selection_kirchhoff`, `chord_budget_saturation`, `uniformCycle_antipodal_optimal`, `fin6_kirchhoffGain_numerator_reversal` |
| `RankOneSpectral.lean` | §4.1–4.2 (Lemmas 4.1–4.2, Theorem 4.3, Lemma 4.4, Theorem 4.5, Corollary 4.6) | `ascEigenvectorBasis`, `modalBeta`, `higherModeTail`, `effRes_eq_sum_eigenbasis`, `chordLaplacian_interlacing`, `secular_dichotomy_of_pos`, `exists_secular_dichotomy_false_at_zero`, `deltaGain_bounds`, `algConn_chordLaplacian_eq_sInf`, `concaveOn_algConn_chordLaplacian`, `hasDerivAt_algConn_chordLaplacian`, `tendsto_algConn_chordLaplacian_atTop`, `higherModeTail_resolvent_le`, `two_mode_secular_comparison`, `sup_deltaGain_sub_le_ceiling_deficit` |
| `PeriodicQuadrature.lean` | App. A.1 (Lemma A.1) | `empiricalCdf`, `abs_empiricalCdf_sub_le`, `abs_avg_sub_integral_le_of_ftc`, `quadrature_discrepancy_contDiff`, `abs_avg_sub_inv_mul_integral_le_of_ftc` |
| `PeriodicEmbedding.lean` | App. A.1 (Lemma A.2) | `piecewise_ftc_of_subdivision`, `periodicCircleLift`, `toPeriodicSobolev`, `norm_sq_toL2_toPeriodicSobolev`, `inner_toL2_toPeriodicSobolev`, `periodicGradEnergy_toPeriodicSobolev`, `periodicMean_toL2_toPeriodicSobolev` |
| `CircleHarmonicSobolev.lean` | App. A.1–A.2 (Lemma A.3, Theorem A.6) | `firstHarmonicProj`, `firstHarmonicSubspace`, `starProjection_firstHarmonicSubspace`, `circle_spectral_gap`, `periodicGradEnergy_sub_firstHarmonicProj`, `abs_le_periodic_sobolev_sup`, `shiftedSinMode`, `shiftedCosMode`, `orthonormal_shiftedModes` |
| `CycleInterpolation.lean` | App. A.1 (Lemmas A.2, A.4, A.5) | `cycleSubdivision`, `cycleInterp`, `cycleInterpDeriv`, `cycleInterpToSobolev`, `dotProduct_laplacianMatrix_eq_periodicGradEnergy`, `integral_cycleInterp_sq_bounds`, `low_energy_mass_transfer`, `bilinear_mass_transfer`, `continuous_mean_control`, `centeredSinTestVec_rayleigh_bounds` |
| `CycleModeBridge.lean` | App. A.2 (Rayleigh bounds & Sobolev bridge) | `algConn_weightedCycle_le_of_discParam`, `eigInc_two_weightedCycle_le_of_discParam`, `four_le_of_discParam_le`, `exists_unit_orth_pair_le_eigInc_three`, `firstHarmonicProj_eq_inner_shiftedModes`, `exists_phase_sign_of_firstHarmonicProj` |
| `SinusoidalModes.lean` | App. A.2 (Theorem A.6, Corollary A.7, Lemma A.8) | `fiedler_vector_nearly_sinusoidal`, `second_mode_nearly_cosine`, `spectral_localization` |
| `AntipodalModeSuppression.lean` | App. A.3 & §4.3 (Corollary A.9, Lemmas A.10–A.11) | `exists_nearAntipodal_vertex`, `nearAntipodalChords_nonempty`, `exists_max_nearAntipodalChord`, `maxEdgeRes_le_totalRes_div_eight`, `exists_comparison_pair_and_beta1_lower_of_sin_approx`, `beta_ratio_le_of_sin_cos_approx`, `modalBeta_antipodal_suppression` |
| `RandomDiscrepancy.lean` | §4.4 & App. A.4 (Theorem A.13, Corollary A.14, Theorem A.15) | `IsIIDBoundedConductance`, `isIIDBoundedConductance_pi`, `measureReal_abs_lStepRes_sub_gt_le`, `iidDiscrepancyConst`, `measureReal_discParam_gt_le`, `measureReal_sup_normPrefixRes_sub_gt_le`, `one_sub_le_measureReal_bounded_and_discParam_le`, `exists_random_to_det_transfer` |
| `DeterministicSelection.lean` | §4.3–4.4 & App. A.3 (Lemmas A.10–A.12, Theorems 4.8, 4.10, Corollary 4.9) | `beta1_lower_disc`, `beta_ratio_disc`, `verify_abstract_chord`, `main_optimal_disc`, `cor_main_optimal_disc_ratio`, `main_optimal_random`, `exists_deterministic_and_random_selection_witness`, `exists_ratio_nondegeneracy_witness_fin4` |
| `ParetoScreening.lean` | §5 & §6.1 (Eqs. (5.1)–(5.10), Algorithm 1, Eqs. (6.4)–(6.6)) | `ParetoDominates`, `paretoEfficientChords`, `coe_paretoEfficientChords_eq_paretoSet`, `normParetoFront`, `kirchhoffGain_eq_fast_spectral`, `strictRecordScan`, `tieRecordScan`, `mem_tieRecordScan_iff`, `normParetoFront_eq_strictRecordScan`, `uniformCycle4_pareto_tie_witness`, `exists_pareto_knee_chord`, `lowFreqDeltaGain`, `rbapsCandidates`, `awRbapsCandidates`, `paretoCoverage`, `paretoAdditiveEps`, `dominatedHypervolume`, `paretoHypervolumeRatio` |
| `../arxiv-2605.24479.lean` | Entrypoint | Re-exports all 14 paper leaf modules |

## Canonical Upstream Carriers and Non-Vacuity Witnesses

- **Carriers**: Every graph, resistance, spectral, Sobolev, stochastic, and multiobjective statement is formulated directly on upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib`: `ElectricalNetwork.ResistorNetwork` and `mpEffectiveResistance`, `Matrix.centeringProj` and `Matrix.IsHermitian.eigenvaluesInc`, `UnitAddTorus.PeriodicSobolev` and `IntervalSubdivision`, `MultiWienerSpace` with `ProbabilityTheory.IsMultiItoProcess`, and `Multiobjective.paretoSet` / `Multiobjective.paretoFront`.
- **Non-vacuity and sharpness witnesses**:
  - `exists_consensusSDE_solution_of_connected` and `exists_consensusSDE_fin3_cycle_witness` construct strong consensus/disagreement SDE solutions on `MultiWienerSpace` and verify convergence of both the average disagreement variance and pairwise resistance variance.
  - `fin6_kirchhoffGain_numerator_reversal` verifies on an explicit non-uniform 6-cycle that endpoint-resistance minimization and Kirchhoff-index maximization select strictly different chords.
  - `exists_deterministic_and_random_selection_witness` constructs joint deterministic (`cDet = 1`) and two-point i.i.d. (`(1/2) δ_1 + (1/2) δ_2`) weighted cycles satisfying every hypothesis of `main_optimal_disc` and `main_optimal_random` simultaneously with `0 < 1 - 4 * exp(-2)`.
  - `exists_ratio_nondegeneracy_witness_fin4` verifies `algConn L = 2 < 4 = eigInc L 2` and `(1/4) * (eigInc L 2 - algConn L) ≤ Δ⋆(1)` on the weighted 4-cycle `(2, 1, 2, 1)`.
  - `exists_secular_dichotomy_false_at_zero` and `uniformCycle4_pareto_tie_witness` furnish concrete finite-cycle counterexamples for the boundary cases recorded in `## Formalization Notes`.
