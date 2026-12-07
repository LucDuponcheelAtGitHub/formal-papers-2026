# Spectral gap of Lee-Yang Hamiltonians (`arXiv:2607.10765v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chaithanya Rayudu and Jun Takahashi, *Spectral gap of Lee-Yang
Hamiltonians* (`arXiv:2607.10765v1`), formalized inside `namespace Papers.arxiv_2607_10765`
across Sections 1–3 and Appendices A–B under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

All compiled definitions, lemmas, propositions, facts, and theorems in Sections 1–3 and
Appendices A–B are proved without `sorry` and without external megatheorem axioms. (Prose-only
algorithmic and historical remarks in Sections 1.1–1.2 contain no numbered mathematical claims.)

## Source & Attribution

- **Title**: *Spectral gap of Lee-Yang Hamiltonians*
- **Author(s)**: Chaithanya Rayudu, Jun Takahashi
- **Copyright**: Copyright © 2026 Chaithanya Rayudu, Jun Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10765 (`arXiv:2607.10765v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_10765.lean` | Umbrella module re-exporting all package leaves |
| `Papers/arxiv_2607_10765/Defs.lean` | Couplings, Lee-Yang condition, Hamiltonians, partition functions, correlators |
| `Papers/arxiv_2607_10765/PauliAlgebra.lean` | Pauli commutation relations, cut commutation, state-sum expansion |
| `Papers/arxiv_2607_10765/OperatorNorms.lean` | Hermiticity, `L⁻¹`, Lee-Yang norm bounds, exact/Trotter moment identities |
| `Papers/arxiv_2607_10765/SuzukiFisher.lean` | Polydisc zero-freeness, Asano contraction, matrix generating polynomials |
| `Papers/arxiv_2607_10765/LeeYangZeroFree.lean` | 2-qubit bond exponential and Trotterized Lee-Yang theorem (`lem:zero_free`) |
| `Papers/arxiv_2607_10765/TrotterBounds.lean` | Partition size bounds, one-step Trotter bounds, Weyl trace-ratio bound |
| `Papers/arxiv_2607_10765/HolderMoments.lean` | Interleaved tracial matrix Hölder inequality and unit moment/correlator bounds |
| `Papers/arxiv_2607_10765/LogPartition.lean` | Holomorphic polydisc log, sign-flip reflections, Borel-Carathéodory bound |
| `Papers/arxiv_2607_10765/TaylorSupport.lean` | Origin Taylor series of `log Z_ε(y)` and connected-cluster degree bound |
| `Papers/arxiv_2607_10765/CorrelationDecay.lean` | Fixed-step exponential decay of Trotterized correlator (`prop:fixed_eps`) |
| `Papers/arxiv_2607_10765/TrotterComparison.lean` | Moment and correlator Trotter error bounds (`lem:trotter_compare`) |
| `Papers/arxiv_2607_10765/LehmannSpectrum.lean` | Lehmann representation, diagonal Pauli-Z Fourier basis, correlator derivative |
| `Papers/arxiv_2607_10765/SpectralGap.lean` | Exact correlation decay (`thm:Z_decay`), spectral gap (`thm:spectral_gap`), non-vacuity |
| `## Formalization Notes` | Formalization notes record (`None.`) |

## Main Source Correspondence

| Source label | Lean declaration(s) |
|:--- |:--- |
| `def:LY_Hamiltonians`, `eq:LY_condition` | `TwoQubitCoupling`, `IsLeeYang`, `TwoQubitBond`, `TwoQubitSystem`, `TwoQubitSystem.IsLeeYang`, `TwoQubitSystem.hamiltonian` |
| `lem:zero_free`, `eq:Trotter_Z_expansion_1`, `eq:Trotter_Z_expansion_2` | `trotterPartFn`, `trotterPartFn_eq_sum_prod`, `trotterPartFn_ne_zero` |
| `eq:LY_with_field_Hamiltonian`, `eq:Gamma_def` | `fieldHamiltonian`, `TwoQubitSystem.bondWeight`, `gammaBound`, `norm_bondHamiltonian_le`, `norm_fieldHamiltonian_le` |
| `lem:size_bounds`, `eq:size_bounds` | `trotterPartFn_zero_eq`, `abs_log_trotterPartFn_zero_le`, `norm_trotterPartFn_le` |
| `eq:two_point_def`, `eq:fS_def`, `eq:Trotter_two-point_correlation_function`, `eq:S_epsilon_def` | `partitionFn`, `thermalState`, `exactExpectation`, `exactTwoPoint`, `exactCorr`, `trotterStep`, `trotterInsertStep`, `trotterCorr` |
| `lem:log_derivative`, `eq:correlator_log` | `trotterCorr_eq_trotterPartFn` |
| `lem:correlator_reduction`, `eq:u_k_def` | `trotterLogPartFn`, `trotterCorrLogDiff`, `trotterCorr_eq_mul_exp_sub_one`, `norm_trotterCorr_le_two_mul_logDiff` |
| `lem:taylor_support` | `taylorCoeffTrotterLog`, `hasSum_taylorCoeffTrotterLog`, `sum_ge_of_taylorCoeffTrotterLog_ne_zero` |
| `lem:logZ_modulus` | `norm_trotterLogPartFn_le` |
| `prop:fixed_eps`, `eq:fixed_eps_bound` | `norm_trotterCorr_le_exp`, `norm_trotterCorr_div_le_exp` |
| `lem:trotter_compare` | `constCT`, `trotter_compare_le` |
| `thm:Z_decay`, `eq:G_K_def`, `eq:Z_decay` | `constG`, `constK`, `norm_exactCorr_le_decay` |
| `lem:lehmann`, `eq:lehmann_decomposition` | `lehmann_representation`, `lehmann_nonneg` |
| `thm:spectral_gap`, `eq:spectral_gap` | `spectral_gap_ge`, `eigenvalues₀_eq_ground_iff`, `finrank_eigenspace_ground_eq_one`, `spectral_gap` |
| `lem:one_step` | `norm_trotterStep_sub_exp_le`, `norm_conjPauliZProd_sub_le` |
| `lem:weyl_ratio` | `trace_pow_ratio_bounds` |
| `fact:tracial_holder`, `eq:schatten_holder` | `norm_trace_interleaved_rpow_le`, `norm_trace_interleaved_pow_le`, `norm_trace_interleaved_pow_same_le` |
| `lem:moment_bounds` | `norm_exactMomentOne_le`, `norm_exactMomentTwo_le`, `norm_trotterMomentOne_le`, `norm_trotterMomentTwo_le`, `norm_exactCorr_le`, `norm_trotterCorr_le` |
| `lem:moment_compare`, `eq:moment_compare_bound` | `norm_exactMomentOne_sub_trotterMomentOne_le`, `norm_exactMomentTwo_sub_trotterMomentTwo_le` |
| Non-vacuity witness | `nonVacuityCoupling`, `nonVacuitySystem`, `nonVacuity_main_theorems` |
