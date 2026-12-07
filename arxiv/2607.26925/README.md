# Sparse Quantum Voxel Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, probabilistic readout guarantees, combinatorial
configuration counts, and ethylamine (`C₂H₇N`) analytical benchmarks from *Sparse Quantum Voxel
Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices*
(`arXiv:2607.26925`).

## Source & Attribution

- **Title**: *Sparse Quantum Voxel Encoding for Readout-Efficient Molecular Geometry Reconstruction on NISQ Devices*
- **Author(s)**: Eros De Simone, Giuseppe Bifulco, Lorenza Di Mauro, Antonio Policicchio, Raoul Heese
- **Copyright**: Copyright © 2026 Eros De Simone, Giuseppe Bifulco, Lorenza Di Mauro, Antonio Policicchio, Raoul Heese (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.26925 (`arXiv:2607.26925v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_26925` and are exported via
`Papers/arxiv_2607_26925.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2607_26925/Defs.lean` | Molecular representation (`Atom`, `Molecule`), centroid centering (`centroid`, `centerMolecule`), cubic 3D voxel grids (`VoxelGrid`), row-major/product bijections (`voxelLinearEquiv`, `combinedIndexEquiv`, `atomConfigEquiv`), qubit count (`qubitCount`), equal-superposition quantum states (`equalSuperpositionState`, `voxelQuantumState`), and outcome classification (`OutcomeClass`, `classifyOutcome`). |
| `Papers/arxiv_2607_26925/Geometry.lean` | Collision-free criterion (`collisionFree_of_sqrt_three_mul_lt`), linear grid refinement (`exists_collisionFree_grid_of_bounds`, `exists_collisionFree_grid`), worst-case quantization error (`quantization_error_le_max`), corner attainment (`quantization_error_attained_at_corner`), minimax optimality (`voxelCenter_minimax_optimal`), and uniform-distribution MSE/RMS error (`quantization_mse_eq`, `quantization_rms_error_eq`). |
| `Papers/arxiv_2607_26925/Combinatorics.lean` | Exact counts for unconstrained (`card_unconstrained_configs`), feasible ordered (`card_orderedVoxelConfig`), unordered distinguishable (`card_unorderedVoxelConfig`), and fixed-composition (`card_fixedCompVoxelConfig`) configurations, factorial/multinomial identities (`orderedConfigCount_eq_factorial_mul_unordered`, `sum_fixedCompConfigCount_eq_unordered`), and monotonicity inequalities. |
| `Papers/arxiv_2607_26925/Quantum.lean` | Qubit-count minimality (`two_pow_qubitCount_sub_one_lt`), bitstring decoding (`bitstring_decode_formula`), unit normalization and permutation invariance (`norm_voxelQuantumState`, `voxelQuantumState_comp_equiv`), Born-rule measurement probabilities (`bornProb_voxelQuantumState`), uniformity of decoded measurements (`decodedVoxelMeasurementPMF_eq_uniformOfFinset`), three-way basis outcome counts, and ground-truth-free SNR monotonicity (`signalToNoiseRatio_mono_space`). |
| `Papers/arxiv_2607_26925/CouponCollector.lean` | Finite-horizon `s`-shot recovery (`observedAtoms`, `IsCompleteReconstruction`, `reconstructionRecall`), single-atom miss probability (`single_atom_miss_prob`), general noisy and uniform erasure-noise tail and confidence bounds (`noisy_confidence_bound`, `erasure_confidence_bound`), end-to-end ideal quantum readout guarantees (`ideal_voxel_confidence_bound`), exact expected recall and `η`-estimator inversion (`expected_recall_erasure`, `etaEstimator_expected_recall`), infinite-horizon stopping-time expectation and variance on `Measure.infinitePi` (`couponStoppingTime_expectation`, `couponStoppingTime_variance`), and `O(A log A)` / Euler–Mascheroni / `π²/6` asymptotics. |
| `Papers/arxiv_2607_26925/Ethylamine.lean` | Concrete ethylamine (`C₂H₇N`) verification: encoding space dimensions (`64`, `192`, `8`, `182`, `64`), every row and column of Table 1 (`ethylamine_table1_voxelCoords`, `ethylamine_table1_linearVoxel`, `ethylamine_table1_combinedIndex`, `ethylamine_collisionFree`), experimental quantization bounds (`Δ_rms = 0.475` Å, `0.82 < Δ_max < 0.83` Å), all 30 ceiling-rounded shot budgets of Table 2, end-to-end ideal and erasure-noise guarantees, and unconditional non-degenerate joint-hypothesis witnesses. |

## Source-to-Lean Correspondence (`arXiv:2607.26925`)

| Paper Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_26925`) |
|---|---|
| Sec. 3.1, Eq. (1) & App. B.3: 3D molecule & centroid centering | `Atom`, `Molecule`, `centroid`, `centerMolecule`, `centroid_centerMolecule`, `dist_centerMolecule`, `centerMolecule_idempotent` |
| Sec. 3.1, Eqs. (2)–(4): cubic voxel grid discretization | `VoxelGrid`, `VoxelGrid.halfExtent`, `VoxelGrid.axisIndex`, `VoxelGrid.voxelCoords`, `VoxelGrid.InGrid`, `VoxelGrid.CollisionFree` |
| Sec. 3.1: collision-free diagonal condition `√3 s_voxel < d_min` & linear grid refinement | `same_voxel_dist_le`, `collisionFree_of_sqrt_three_mul_lt`, `exists_collisionFree_grid_of_bounds`, `exists_collisionFree_grid` |
| Sec. 3.1, Eqs. (5)–(6): 3D-to-1D & product encoding | `voxelLinearEquiv`, `voxelLinearEquiv_val`, `voxelLinearEquiv_symm_val`, `combinedIndexEquiv`, `combinedIndexEquiv_val`, `combinedIndexEquiv_symm_val`, `atomConfigEquiv` |
| Sec. 3.1, Eq. (7): unconstrained `C^A` and feasible ordered count `\hat{C}` | `card_unconstrained_configs`, `OrderedVoxelConfig`, `card_orderedVoxelConfig`, `orderedConfigCount_eq_descFactorial_mul_pow`, `orderedConfigCount_le_total` |
| App. A, Eq. (14): unordered count `\hat{C}' = \binom{V^3}{A} T^A` and `\hat{C} = A! \hat{C}'` | `UnorderedVoxelConfig`, `card_unorderedVoxelConfig`, `orderedConfigCount_eq_factorial_mul_unordered`, `unorderedConfigCount_le_orderedConfigCount` |
| App. A, Eq. (15): fixed-composition multinomial count `\hat{C}''` | `FixedCompVoxelConfig`, `card_fixedCompVoxelConfig`, `fixedCompConfigCount_le_unorderedConfigCount`, `sum_fixedCompConfigCount_eq_unordered` |
| Sec. 3.1, Eqs. (8)–(9): qubit count `n = ⌈log₂(V^3 T)⌉`, state `|ψ_{M^*}⟩`, permutation invariance | `qubitCount`, `configCount_le_two_pow_qubitCount`, `two_pow_qubitCount_sub_one_lt`, `voxelQuantumState`, `norm_voxelQuantumState`, `voxelQuantumState_comp_equiv` |
| Sec. 3.2, Eqs. (10)–(11): bitstring decoding & uniform Born-rule readout | `bitstring_decode_formula`, `bornProb_voxelQuantumState`, `decodedVoxelMeasurementPMF`, `decodedVoxelMeasurementPMF_eq_uniformOfFinset`, `decodedVoxelMeasurementPMF_apply_atom` |
| Sec. 3.2 & App. C.1: stopping-time expectation `A H_A`, variance `A^2 ∑ 1/i^2 - A H_A`, asymptotics | `couponMeasure`, `couponStoppingTime`, `couponStoppingTime_tail_eq_iid`, `couponStoppingTime_expectation`, `couponStoppingTime_variance`, `couponStoppingTime_expectation_bounds`, `couponStoppingTime_expectation_eulerMascheroni`, `couponStoppingTime_expectation_isBigO`, `couponStoppingTime_variance_tendsto` |
| Sec. 3.2 & App. C.1–C.2: ideal, general noisy, and uniform erasure-noise confidence shot bounds | `single_atom_miss_prob`, `noisy_incomplete_prob_le_sum_pow`, `noisy_incomplete_prob_le_sum_exp`, `noisy_incomplete_prob_le_card_mul_exp_min`, `noisy_confidence_bound`, `erasure_confidence_bound`, `ideal_voxel_incomplete_prob_le_pow`, `ideal_voxel_incomplete_prob_le_exp`, `ideal_voxel_confidence_bound` |
| Sec. 3.3, Eq. (12): voxel-center decoding, minimax `Δ_max = (√3/2) s_voxel`, uniform `Δ_rms = s_voxel / 2` | `VoxelGrid.voxelCenter`, `abs_sub_voxelCenter_le`, `quantization_error_le_max`, `quantization_error_attained_at_corner`, `voxelCenter_minimax_optimal`, `quantization_mse_eq`, `quantization_rms_error_eq` |
| Sec. 4.1 & Table 1: ethylamine `C₂H₇N` 4×4×4 voxelization, collision-freeness, quantization error | `ethylamineGrid`, `ethylamineMolecule`, `ethylamine_voxelCount`, `ethylamine_configCount`, `ethylamine_qubitCount`, `ethylamine_table1_voxelCoords`, `ethylamine_table1_linearVoxel`, `ethylamine_table1_combinedIndex`, `ethylamine_collisionFree`, `ethylamine_rms_error`, `ethylamine_max_error_bounds`, `ethylamine_refined_collisionFree_witness` |
| Sec. 4.2: three-way outcome classification & `(10, 182, 64)` partition | `OutcomeClass`, `classifyOutcome`, `card_correctAtom_outcomes`, `card_emptyVoxel_outcomes`, `card_invalidIndex_outcomes`, `shot_counts_partition`, `ethylamine_outcome_counts` |
| Sec. 4.3 & App. C.4: reconstruction recall, expected recall, `η`-estimator, SNR proxy | `observedAtoms`, `reconstructionRecall`, `reconstructionRecall_mem_Icc`, `reconstructionRecall_eq_one_iff`, `expected_recall_eq`, `expected_recall_erasure`, `etaEstimator`, `etaEstimator_expected_recall`, `signalToNoiseRatio`, `signalToNoiseRatio_eq_mul_div`, `signalToNoiseRatio_mono_space` |
| App. C.3, Table 2: all 30 ceiling-rounded shot budgets & end-to-end ethylamine guarantees | `shotBudgetReal`, `ethylamine_table2_confidence_90`, `ethylamine_table2_confidence_95`, `ethylamine_table2_confidence_975`, `ethylamine_table2_confidence_99`, `ethylamine_table2_confidence_999`, `ethylamine_table2_confidence_9999`, `ethylamine_ideal_confidence_47`, `ethylamine_ideal_confidence_70`, `ethylamine_ideal_confidence_116`, `ethylamineErasurePMF_confidence_bound`, `ethylamineErasurePMF_expected_recall` |

## Upstream Libraries Reused

- **`Mathlib`**: `EuclideanSpace ℝ (Fin 3)`, `finProdFinEquiv`, `Nat.clog`, `Nat.descFactorial`, `Nat.multinomial`, `MeasureTheory.Measure.infinitePi`, `ProbabilityTheory.cond`, `ProbabilityTheory.variance`, `harmonic`, `Real.eulerMascheroniConstant`, `hasSum_zeta_two`, `Real.log_two_{gt,lt}_d9`, `Real.log_five_{gt,lt}_d9`, `Real.log_ten_eq`.
- **`Cslib`**: `Cslib.BitString`, `Cslib.Probability.PMF.uniformOfFinset`, `Cslib.Probability.PMF.uniformOfFintype`.
- **`CslibFrontier`**: `Cslib.BitString.equivFin`, `Cslib.BitString.indexBits`, `Cslib.Quantum.Qubits`, `Cslib.Quantum.ket`, `Cslib.Quantum.measure`, `Cslib.Quantum.measureProb`, `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.toOuterMeasure_*`, `Cslib.Probability.PMF.toMeasure_pi`.

## Scope

Every mathematical definition, theorem, combinatorial formula, probabilistic readout bound, moment
identity, asymptotic limit, and analytical table entry (Tables 1 and 2) in `arXiv:2607.26925` is
formalized and proved unconditionally under standard Lean axioms. Empirical quantum hardware
measurements on *IBM Kingston*, noisy simulator runs calibrated to *IBM Fez*, Qiskit circuit
transpilation depth distributions, and MMFF94 force-field geometry optimization runs (Sections
4.1–4.3 and Appendices B, D, and E) are experimental data rather than mathematical claims and are
outside the scope of formal proof.
